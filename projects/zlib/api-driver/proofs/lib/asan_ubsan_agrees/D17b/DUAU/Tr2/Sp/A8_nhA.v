(*                      (                      ;                   ): code-free cut. The r2 ASan+UBSan library module
                            , the AU twin of               's ASan                          (md5
                                   , replay 0) by            's               (         ): module paths D17b.DUA.Tr2 ->
   D17b.DUAU.Tr2, AddrA -> AddrAU. Every name and statement kept. Proof-only change: a8A_line_len cites the printf-length
   facts from the AU A_libfullA (restated there from the ASan A_copyTA, which has no AU twin); the Require of
   A_nsiteS / A_copyTA (no AU twins) is dropped and A_libfullA Required. THE ASAN TEXT's HEADER FOLLOWS. *)
(*                                  (                    under                  ;                      /       , by
   agreement with          ): the r2 ASan library module D17b/DUA/Tr2/Sp/A8_nhA.v. Base:           's relabel e11
   D17b/DUA/Tr2/Sp/A8_nhA.v (md5                                 ; replay 0), code-free. Every name and statement kept
   (         's list: a8A_line, a8A_line_len, a8A_line_bytes, rc_ok_snezA, rw_cells_atA, implMDA_hd_newA, dsh_factsA,
   a8A_gzh_nulA, a8A_gzh_xlenA, olenA, pre_lbl_apartA, obufA_facts, a8A_newheadA). No change to the base text. *)
(* r1 = r0 d2cea6ed with THIS HEADER LINE ONLY (no code byte changed), by             's word: THE HEADER HELPERS
   HERE ([hd_lookup_snocA], [rapA], [hdr_rngsA], [ranges_apartA_nil] / [_cons], [hdr_rngs_apartA], [hdr_rngs_inA],
   [rw_cells_atA], [gzh_cellsA_A8], [implMDA_hd_newA], [a8A_gzh_nulA], [a8A_gzh_xlenA], [osomeA], [olenA]; and
   Orig/DUA/ZtLawsPfA's [hd_update_freshA]) ARE CODE-FREE AND MAY BE CITED BY ARM 18's HAND (        inf_header meets
   the same header node at the ASan image).
   r0 (      ,                 ,           ; G2 piece 3, the ASan ORIGINAL image; arm 8 [def_header], MINE). UNREAD.
   Orig/DUA/Sp/A8_nhA.v: THE CODE-FREE HELPERS OF THE PATCHED DUA/Sp/A8_tailA.v (        ) THAT ONLY ARM 8's TAIL
   CALLS: the note's line, the header record's ranges, the struct's cells as ZtRepA's view, hd_new as a model step,
   deflateSetHeader_m's facts, and [a8A_newheadA]: hd_new's record over the grown arena (by ZtLawsA.LU_NEW_HEAD_A,
   the Section hypothesis NEW_HEAD, a law of the representation: its discharge is Orig/DUA/LuNewHeadA's).
   They had NO Orig home (my kit Orig/DUA/Sp/A8_tailA.v r3          holds only the names other arms cite, and stays
   as it is: no kit edition for these). No code address, no register, no frame of dsl_step is named here.
   VERBATIM RANGES of the patched text (made by                               every byte kept but the module paths
   that have an Orig twin, which gain the `Orig.` segment): l.56-86, 92-236, 248-250 (top level) and, inside the
   Section, l.413-453 ([pre_apart_genA], [pre_old_apartA]), l.536-555 ([pre_lbl_apartA]), l.638-807 ([obufA_facts],
   [a8A_newheadA]).
   NOT COPIED: l.87-91 [hd_update_freshA]: the same lemma stands in Orig/DUA/ZtLawsPfA.v (l.88); it is CITED (one
   local notation keeps the verbatim proof line resolving). l.238-246 (mfA_tputA .. mfA_of_mf8) are       's
   A_libfullA's.
   NOT VERBATIM: the import block (my A8_tailA r3's, plus the Requires these ranges read) and the Section's opening.
   No watched word. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileS A_refileA A_ksiteA ArmKit25A ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_libfullA.   (* AU: the printf-length facts' home (ASan: Sp/A_copyTA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_pendGLA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtLawsA ZtLawsPfA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_lemA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitTD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
(* CITED, not restated: the patched A8_tailA's own copy of this lemma (its l.87-91) is                   's *)
Local Notation hd_update_freshA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtLawsPfA.hd_update_freshA.

(* VERBATIM: the patched A8_tailA.v l.56-86 (module paths with an Orig twin gain `Orig.`) *)
(* ===================================================================== *)
(** ** The note's line (U's A8_tail.a8_line)                              *)
(* ===================================================================== *)
Definition a8A_line (wb xl nmf cmf hc rw rcv : Z) : list Z :=
  s"def_header wb=" ++ sdecZ wb ++ s" xlen=" ++ udecZ xl ++ s" name=" ++ sdecZ nmf ++ s" comm=" ++ sdecZ cmf
  ++ s" hcrc=" ++ sdecZ hc ++ s" rw=" ++ sdecZ rw ++ s" rc=" ++ sdecZ rcv ++ nl.
Lemma a8A_line_len : forall wb xl nmf cmf hc rw rcv, 1 <= zlength (a8A_line wb xl nmf cmf hc rw rcv) <= 239.
Proof.
  intros wb xl nmf cmf hc rw rcv. unfold a8A_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (A_libfullA.sdecZ_lengthCT wb) as L1. pose proof (A_libfullA.udecZ_lengthCT xl) as L2.
  pose proof (A_libfullA.sdecZ_lengthCT nmf) as L3. pose proof (A_libfullA.sdecZ_lengthCT cmf) as L4.
  pose proof (A_libfullA.sdecZ_lengthCT hc) as L5. pose proof (A_libfullA.sdecZ_lengthCT rw) as L6.
  pose proof (A_libfullA.sdecZ_lengthCT rcv) as L7. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6, L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ xl). generalize dependent (sdecZ nmf).
  generalize dependent (sdecZ cmf). generalize dependent (sdecZ hc). generalize dependent (sdecZ rw).
  generalize dependent (sdecZ rcv). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma a8A_line_bytes : forall wb xl nmf cmf hc rw rcv, Forall (fun ch => 0 <= ch < 256) (a8A_line wb xl nmf cmf hc rw rcv).
Proof.
  intros. unfold a8A_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** rc's 0 / 1 as dsl.c computes it ([rc != 0]) and as the model's [rc_okZ] *)
Lemma rc_ok_snezA : forall rcv, (rcv = Z_OK \/ rcv = Z_STREAM_ERROR) -> Z.b2z (0 <? bv_unsigned (Z_to_bv 64 rcv)) = rc_okZ rcv.
Proof. intros rcv [-> | ->]; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(** ** Header records, ranges, the payload arena (U's U_header / LuNewHeadU helpers, over ablk3) *)
(* ===================================================================== *)

(* VERBATIM: the patched A8_tailA.v l.92-236 (module paths with an Orig twin gain `Orig.`) *)

Lemma hd_lookup_snocA : forall (l : list (Z * gz_header)) id g, ~ In id (map fst l) -> hd_lookup (l ++ [(id, g)]) id = g.
Proof.
  induction l as [|[i x] l IH]; intros id g NI; cbn [app hd_lookup map fst In] in *.
  - rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec i id) as [->|NE]; [exfalso; apply NI; left; reflexivity|]. apply IH. tauto.
Qed.

Lemma in_pre_pay_arenaA : forall (pre LA : list ablk3) b, In b pre -> (4 <= length LA)%nat ->
  In b (A_hsiteS.pay_arenaA (pre ++ LA)).
Proof.
  intros pre LA b Hb L4. unfold A_hsiteS.pay_arenaA.
  rewrite length_app. replace (length pre + length LA - 4)%nat with (length pre + (length LA - 4))%nat by lia.
  rewrite firstn_app_2. apply in_or_app. left. exact Hb.
Qed.

Definition rapA (p n q k : Z) : Prop := p + n <= q \/ q + k <= p.

(** the new header's ranges: the struct, then the granted buffers *)
Definition hdr_rngsA (eok nok cok : bool) (h ex em nz nm cz cm : Z) : list (Z * Z) :=
  (h, 80) :: ((if eok then [(ex, em)] else []) ++ (if nok then [(nz, nm)] else []) ++ (if cok then [(cz, cm)] else [])).

Lemma ranges_apartA_nil : ZtRepA.ranges_apartA [].
Proof. intros i j a b _ Ha. destruct i; discriminate Ha. Qed.
Lemma ranges_apartA_cons : forall r rs, (forall b, In b rs -> fst r + snd r <= fst b \/ fst b + snd b <= fst r) ->
  ZtRepA.ranges_apartA rs -> ZtRepA.ranges_apartA (r :: rs).
Proof.
  intros r rs H RA [|i] [|j] a b NE Ha Hb; cbn [nth_error] in Ha, Hb.
  - exfalso. apply NE. reflexivity.
  - injection Ha as <-. exact (H b (nth_error_In _ _ Hb)).
  - injection Hb as <-. destruct (H a (nth_error_In _ _ Ha)); [right|left]; assumption.
  - apply (RA i j a b); [lia| exact Ha| exact Hb].
Qed.

Lemma hdr_rngs_apartA : forall (eok nok cok : bool) h ex em nz nm cz cm,
  0 <= em -> 0 <= nm -> 0 <= cm ->
  (eok = true -> rapA ex em h 80) -> (nok = true -> rapA nz nm h 80 /\ (eok = true -> rapA nz nm ex em)) ->
  (cok = true -> rapA cz cm h 80 /\ (eok = true -> rapA cz cm ex em) /\ (nok = true -> rapA cz cm nz nm)) ->
  ZtRepA.ranges_apartA (hdr_rngsA eok nok cok h ex em nz nm cz cm).
Proof.
  intros eok nok cok h ex em nz nm cz cm E0 N0 C0 AE AN AC. unfold hdr_rngsA.
  destruct eok, nok, cok; cbn [app];
    repeat match goal with
           | H : true = true -> _ |- _ => specialize (H eq_refl)
           | H : _ /\ _ |- _ => destruct H
           end;
    unfold rapA in *;
    repeat (apply ranges_apartA_cons; [let b := fresh "b" in let Hb := fresh "Hb" in intros b Hb; cbn [In] in Hb;
                                       repeat (destruct Hb as [Hb|Hb]; [subst b; cbn [fst snd]; lia|]); destruct Hb|]);
    apply ranges_apartA_nil.
Qed.

Lemma hdr_rngs_inA : forall (eok nok cok : bool) h ex em nz nm cz cm (pre : list ablk3) hb,
  In hb pre -> ab3_addr hb + 16 <= h -> h + 80 <= ab3_addr hb + ab3_size hb ->
  (eok = true -> exists b, In b pre /\ ab3_addr b <= ex /\ ex + em <= ab3_addr b + ab3_size b) ->
  (nok = true -> exists b, In b pre /\ ab3_addr b <= nz /\ nz + nm <= ab3_addr b + ab3_size b) ->
  (cok = true -> exists b, In b pre /\ ab3_addr b <= cz /\ cz + cm <= ab3_addr b + ab3_size b) ->
  ZtLawsA.ranges_in_blocksA (hdr_rngsA eok nok cok h ex em nz nm cz cm) pre.
Proof.
  intros eok nok cok h ex em nz nm cz cm pre hb Hhb H1 H2 BE BN BC r Hr. unfold hdr_rngsA in Hr.
  destruct Hr as [<-|Hr]; [exists hb; cbn [fst snd]; split; [exact Hhb| lia]|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [destruct eok; [destruct Hr as [<-|[]]; exact (BE eq_refl)| destruct Hr]|].
  apply in_app_or in Hr. destruct Hr as [Hr|Hr]; [destruct nok; [destruct Hr as [<-|[]]; exact (BN eq_refl)| destruct Hr]|].
  destruct cok; [destruct Hr as [<-|[]]; exact (BC eq_refl)| destruct Hr].
Qed.

Section Cells.
  Context {rc : runConstT}.

  Lemma rw_cells_atA : forall m A cs, rw_cells psegs m A cs -> forall k c rest, skipn k cs = c :: rest ->
    rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) [c].
  Proof.
    intros m A cs H k c rest E. rewrite <- (firstn_skipn k cs), E in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in H. destruct H as [_ H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ [c] rest)) in H.
    exact (proj1 H).
  Qed.

  (** the struct's fields (A8_lemA.a8A_hcells) are ZtRepA's view of the model header *)
  Lemma gzh_cellsA_A8 : forall m HA id s (tx tm xf os ex el nz cz hc : Z) (eo no co : option (list Z)),
    rw_cells psegs m s (a8A_hcells tx tm xf os ex el nz cz hc) ->
    0 < s -> s mod 8 = 0 -> s + 2^8 <= 2^64 ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) eo ex -> ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) no nz ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) co cz ->
    0 <= tm < 2^64 -> 0 <= el < 2^32 -> -2^31 <= tx < 2^31 -> -2^31 <= xf < 2^31 -> -2^31 <= os < 2^31 ->
    -2^31 <= hc < 2^31 ->
    ZtRepA.gzh_cellsA m HA id s (mkGZH tx tm xf os eo el 0 no 0 co 0 hc 0).
  Proof.
    intros m HA id s tx tm xf os ex el nz cz hc eo no co HF S0 S8 SB OE ON OC TMR ELR TXR XFR OSR HCR.
    unfold ZtRepA.gzh_cellsA. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name
                                   gzh_name_max gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [lia|]. split; [lia|]. split; [lia|]. exists ex, nz, cz.
    split; [exact OE|]. split; [exact ON|]. split; [exact OC|].
    pose proof (rw_cells_atA _ _ _ HF 0 _ _ eq_refl) as F0. pose proof (rw_cells_atA _ _ _ HF 2 _ _ eq_refl) as F8.
    pose proof (rw_cells_atA _ _ _ HF 3 _ _ eq_refl) as F16. pose proof (rw_cells_atA _ _ _ HF 4 _ _ eq_refl) as F20.
    pose proof (rw_cells_atA _ _ _ HF 5 _ _ eq_refl) as F24. pose proof (rw_cells_atA _ _ _ HF 6 _ _ eq_refl) as F32.
    pose proof (rw_cells_atA _ _ _ HF 7 _ _ eq_refl) as F36. pose proof (rw_cells_atA _ _ _ HF 8 _ _ eq_refl) as F40.
    pose proof (rw_cells_atA _ _ _ HF 9 _ _ eq_refl) as F48. pose proof (rw_cells_atA _ _ _ HF 11 _ _ eq_refl) as F56.
    pose proof (rw_cells_atA _ _ _ HF 12 _ _ eq_refl) as F64. pose proof (rw_cells_atA _ _ _ HF 13 _ _ eq_refl) as F68.
    pose proof (rw_cells_atA _ _ _ HF 14 _ _ eq_refl) as F72.
    cbn [firstn a8A_hcells cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in F0, F8, F16, F20, F24, F32, F36, F40,
      F48, F56, F64, F68, F72.
    split; [exact F0|]. split; [exact F8|]. split; [exact F16|]. split; [exact F20|]. split; [exact F24|].
    split; [exact F32|]. split; [exact F36|]. split; [exact F40|]. split; [exact F48|]. split; [exact F56|].
    split; [exact F64|]. split; [exact F68|]. split; [exact F72|].
    lia.
  Qed.
End Cells.

Section RunHd.
  Context {rc : runConstT}.
  (** hd_new, a model step (U's U_header.implMD_hd_new) *)
  Lemma implMDA_hd_newA : forall {B} RNG (h : gz_header) (k : Z -> MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k (zt_next_hid (d_t d)) (sd_t d (snd (zt_new_head (d_t d) h)))) s Q ms ->
    implMDA RNG (bindD (ZArmsGen.hd_new h) k d) s Q ms.
  Proof.
    intros B RNG h k d s Q ms H. apply A_hsiteA.implMDA_bindD_cps.
    unfold ZArmsGen.hd_new, tget.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitTD.implMDA_pure_bindA. cbn [fst snd].
    unfold zt_new_head at 1. cbv beta iota zeta. unfold tput.
    apply A_hsiteA.implMDA_modify_bind. apply A_hsiteA.implMDA_retD'.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd]. exact H.
  Qed.
End RunHd.

(** deflateSetHeader_m: the same blocks; the gzhead is the id, or nothing changed (U's A8_hdr.dsh_facts) *)
Lemma dsh_factsA : forall ds hid ds' rcv, deflateSetHeader_m ds hid = (ds', rcv) ->
  LibRepA.def_blksA ds' = LibRepA.def_blksA ds
  /\ ((ds' = set_gzhead ds hid /\ rcv = Z_OK) \/ (ds' = ds /\ rcv = Z_STREAM_ERROR)).
Proof.
  intros ds hid ds' rcv E. unfold deflateSetHeader_m in E.
  destruct (_ || _)%bool; inversion E; subst; split; auto.
Qed.

(** the new header's NUL-terminated strings and extra length (U's A8_hdr.a8_gzh_nul / a8_gzh_xlen) *)
Lemma a8A_gzh_nulA : forall text time os xf hcrc ex (nm cm : option (list Z)),
  (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) ->
  ZtInvU.hdr_nul (a8A_gzh text time os xf hcrc ex nm cm).
Proof. intros text time os xf hcrc ex nm cm HN HC. split; [exact HN| exact HC]. Qed.
Lemma a8A_gzh_xlenA : forall text time os xf hcrc ex nm cm, ZtInvU.hdr_xlen (a8A_gzh text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm l E. unfold a8A_gzh in *. cbn [gzh_extra gzh_extra_len] in *. subst ex.
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_le (zlength l) (2^16)) as X.
  unfold zlength in *. pose proof (Nat2Z.is_nonneg (length l)). apply X; lia.
Qed.

(* VERBATIM: the patched A8_tailA.v l.248-250 (module paths with an Orig twin gain `Orig.`) *)
(** an optional buffer of the header: none, or granted *)
Definition osomeA (o : option (list Z)) : bool := match o with Some _ => true | None => false end.
Definition olenA (o : option (list Z)) : Z := match o with Some l => Z.of_nat (length l) | None => 0 end.

Section A8NH.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  (** the new header's law at the library (the patched Section's hypothesis, word for word; a law of the
      representation: discharged at the closure by Orig/DUA/LuNewHeadA) *)
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.

(* VERBATIM: the patched A8_tailA.v l.413-453 (module paths with an Orig twin gain `Orig.`) *)
  (** two blocks at different places of the new blocks are apart *)
  Lemma pre_apart_genA : forall F RNG s pre LA2 LBL m q1 b1 q2 b2 q3,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> pre = q1 ++ b1 :: q2 ++ b2 :: q3 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m q1 b1 q2 b2 q3 HP E.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_r in ND.
    rewrite E in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [map] in ND.
    apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros X. apply NI. rewrite X. apply in_map. apply in_or_app. right. left. reflexivity. }
    assert (IN1 : In (to_ablock b1) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. rewrite E.
      apply in_or_app. right. left. reflexivity. }
    assert (IN2 : In (to_ablock b2) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. rewrite E.
      apply in_or_app. right. right. apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

  (** a new block and an old arena block are apart *)
  Lemma pre_old_apartA : forall F RNG s pre LA2 LBL m b1 b2,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In b1 pre -> In b2 LA2 ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros X. exact (nodup_app_apartA _ _ _ ND (in_map _ _ _ H1) ltac:(rewrite X; apply in_map; exact H2)). }
    assert (IN1 : In (to_ablock b1) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact H1. }
    assert (IN2 : In (to_ablock b2) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. exact H2. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

(* VERBATIM: the patched A8_tailA.v l.536-555 (module paths with an Orig twin gain `Orig.`) *)
  (** a new block and a library block are apart *)
  Lemma pre_lbl_apartA : forall F RNG s pre LA2 LBL m b1 b2,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> In b1 pre -> In b2 LBL ->
    ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1.
  Proof.
    intros F RNG s pre LA2 LBL m b1 b2 HP H1 H2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
    rewrite map_app in ND.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros X. refine (nodup_app_apartA _ _ _ ND _ _).
      - apply in_map. apply in_or_app. left. exact H1.
      - rewrite X. apply in_map. exact H2. }
    assert (IN1 : In (to_ablock b1) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. left. apply in_or_app. left. exact H1. }
    assert (IN2 : In (to_ablock b2) (LBa F (pre ++ LA2) LBL)).
    { apply In_LBa_l. apply in_or_app. right. apply in_or_app. right. exact H2. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1 IN2 NE) as D.
    destruct b1 as [[p1 A1] k1], b2 as [[p2 A2] k2]. unfold ab3_addr, ab3_size. cbn in D |- *. lia.
  Qed.

(* VERBATIM: the patched A8_tailA.v l.638-807 (module paths with an Orig twin gain `Orig.`) *)
  (** a granted buffer: its block among the new ones, its payload inside it, below ATOP *)
  Lemma obufA_facts : forall F RNG s pre LA2 LBL m q o a,
    AHEAPa (ac_L F) RNG (psa_m s) (LBa F (pre ++ LA2) LBL) m -> actx_siteA F -> (forall b, In b q -> In b pre) ->
    obufA q o a m -> o <> None ->
    exists b, q = [b] /\ In b pre /\ a = ab3_addr b + 16 /\ ab3_size b = 16 + olenA o /\ 0 <= ab3_addr b
              /\ ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros F RNG s pre LA2 LBL m q [l|] a HP AOK SUB OB NN; [| exfalso; exact (NN eq_refl)].
    destruct OB as (pb & Ab & -> & -> & _ & _ & _). exists (pb, Ab, 16 + zlength l).
    pose proof (pre_blkA AI F RNG s pre LA2 LBL m (pb, Ab, 16 + zlength l) AOK HP (SUB _ (or_introl eq_refl))) as (B0 & BT & _).
    split; [reflexivity|]. split; [exact (SUB _ (or_introl eq_refl))|]. unfold ab3_addr, ab3_size, olenA, zlength in *.
    cbn [fst snd] in *. lia.
  Qed.

  (** hd_new's record over the grown arena (U's A8_newhd.a8_newhead): from the invariant at H, the header's 80 bytes and
      its three buffers, the library at the table with the new record, with HA extended by the record's four keys *)
  Lemma a8A_newheadA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (p : aptrA) A
      (text hcrc : bool) (time : Z) (os xf : N) (ex nm cm : option (list Z)) (exa nma cma : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> (4 <= length LA2)%nat ->
    a8A_bufsA pre (p, A, 96) m ex nm cm exa nma cma ->
    rw_cells psegs m (A + 16) (a8A_hcells (Z.b2z text) time (Z.of_N xf) (Z.of_N os) exa
                                (match ex with Some l => zlength l | None => 0 end) nma cma (Z.b2z hcrc)) ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    let hid := zt_next_hid (d_t d) in
    let gh := a8A_gzh text time os xf hcrc ex nm cm in
    exists HA', HA' hid = Some (A + 16) /\ 0 < hid
      /\ LIBX m (sd_t d (snd (zt_new_head (d_t d) gh))) ps (pre ++ LA2) LBL HA'
      /\ In hid (map fst (zt_heads (snd (zt_new_head (d_t d) gh))))
      /\ hd_lookup (zt_heads (snd (zt_new_head (d_t d) gh))) hid = gh
      /\ ~ In hid (map fst (zt_ibufs (snd (zt_new_head (d_t d) gh)))).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv p A text hcrc time os xf ex nm cm exa nma cma
           AX AOK L4 BUFS HC TMR OSR XFR.
    cbv zeta.
    set (hid := zt_next_hid (d_t d)). set (gh := a8A_gzh text time os xf hcrc ex nm cm).
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI & PWS & LR2 & ABO2).
    pose proof MO as (_ & _ & _ & _ & _ & HP & _).
    fold (LBa F (pre ++ LA2) LBL) in HP.
    destruct LR2 as (HA2 & LX2).
    pose proof (LibRepAP.lrx_vmA SD SI ZtRepA.trepA ZtRepA.tfpA m d2 d ps LA2 LBL HA2 LX2 EH ET EB) as LXd.
    pose proof LXd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    pose proof ZTI as ((HF & H1) & IB & _).
    assert (NIH : ~ In hid (map fst (zt_heads (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k g] & Ek & He). rewrite Forall_forall in HF.
      specialize (HF _ He). cbn [fst] in Ek, HF. subst hid. lia. }
    assert (NIB : ~ In hid (map fst (zt_ibufs (d_t d)))).
    { intros Hk. apply in_map_iff in Hk. destruct Hk as ([k b] & Ek & He). cbn [fst] in Ek. subst k. exact (NIH (IB _ _ He)). }
    assert (HD1 : zt_heads (snd (zt_new_head (d_t d) gh)) = zt_heads (d_t d) ++ [(hid, gh)]).
    { unfold zt_new_head. cbn [snd zt_heads]. apply hd_update_freshA. exact NIH. }
    assert (HID0 : 0 < hid) by (subst hid; lia).
    (* ---- the new blocks ---- *)
    destruct BUFS as (qe & qn & qc & EPRE & OE & ON & OC).
    assert (INH : In (p, A, 96) pre) by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    assert (SUBE : forall b, In b qe -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBN : forall b, In b qn -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    destruct (hdr_factsA AI F RNG s pre LA2 LBL m p A HP INH) as (HA16 & HTOP & H16 & _).
    (* ---- HA': HA2 plus the new id's keys ---- *)
    set (HA' := fun k => if k =? hid then Some (A + 16)
                         else if k =? ZtRepA.hkeyA hid 1 then (if osomeA ex then Some exa else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 2 then (if osomeA nm then Some nma else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 3 then (if osomeA cm then Some cma else HA2 k)
                         else HA2 k).
    assert (HA'0 : HA' hid = Some (A + 16)) by (unfold HA'; rewrite Z.eqb_refl; reflexivity).
    assert (HA'1 : HA' (ZtRepA.hkeyA hid 1) = if osomeA ex then Some exa else HA2 (ZtRepA.hkeyA hid 1)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 1) hid)) by (unfold ZtRepA.hkeyA; lia). rewrite Z.eqb_refl.
      reflexivity. }
    assert (HA'2 : HA' (ZtRepA.hkeyA hid 2) = if osomeA nm then Some nma else HA2 (ZtRepA.hkeyA hid 2)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (HA'3 : HA' (ZtRepA.hkeyA hid 3) = if osomeA cm then Some cma else HA2 (ZtRepA.hkeyA hid 3)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 2))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (AGR : forall k, k <> hid -> k <> ZtRepA.hkeyA hid 1 -> k <> ZtRepA.hkeyA hid 2 -> k <> ZtRepA.hkeyA hid 3 ->
                    HA' k = HA2 k).
    { intros k N0 N1 N2 N3. unfold HA'. rewrite (proj2 (Z.eqb_neq k hid) N0), (proj2 (Z.eqb_neq k _) N1),
        (proj2 (Z.eqb_neq k _) N2), (proj2 (Z.eqb_neq k _) N3). reflexivity. }
    (* ---- the buffers' representation ---- *)
    assert (OBP : forall q o a key, obufA q o a m -> HA' key = (if osomeA o then Some a else HA2 key) ->
                    ZtRepA.obuf_ptrA HA' key o a).
    { intros q [l|] a key OB HK; [exact HK| exact (proj2 OB)]. }
    assert (OBF : forall q o a key, (forall b, In b q -> In b pre) -> obufA q o a m ->
                    HA' key = (if osomeA o then Some a else HA2 key) -> ZtRepA.obuf_cellsA m (pre ++ LA2) HA' key o).
    { intros q [l|] a key SUB OB HK; [| exact I].
      destruct (obufA_facts F RNG s pre LA2 LBL m q (Some l) a HP AOK SUB OB ltac:(discriminate))
        as (b & Eq & Hb & Ea & Sb & B0 & BT).
      destruct OB as (pb & Ab & Eq' & Ea' & RC & BY & LN). exists a. split; [exact HK|].
      pose proof (@ATOP_hi rc) as AH. unfold olenA, zlength in *.
      split; [exists b; split; [apply in_pre_pay_arenaA; [exact Hb| exact L4]| split; [exact Ea| lia]]|].
      split; [rewrite Ea'; exact RC|]. split; [lia|]. split; [lia|]. split; [lia| exact BY]. }
    assert (OLN : forall q o a, obufA q o a m -> 0 <= olenA o <= 256).
    { intros q [l|] a OB; [destruct OB as (_ & _ & _ & _ & _ & _ & LN); unfold olenA, zlength in *; lia| unfold olenA; lia]. }
    (* ---- the new header's representation ---- *)
    assert (HR : ZtRepA.head_repA m (pre ++ LA2) HA' (hid, gh)).
    { unfold ZtRepA.head_repA. split; [exact HID0|]. split; [| split; [| split]].
      - exists (A + 16). split; [exact HA'0|]. split.
        + exists (p, A, 96). split; [apply in_pre_pay_arenaA; [exact INH| exact L4]|].
          change (Z.of_N SIZEOF_gz_header) with 80. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
        + unfold gh, a8A_gzh. pose proof (@ATOP_hi rc) as AH.
          eapply gzh_cellsA_A8; [exact HC| lia| clear - H16; Z.div_mod_to_equations; lia| lia
                                | apply (OBP _ _ _ _ OE); exact HA'1| apply (OBP _ _ _ _ ON); exact HA'2
                                | apply (OBP _ _ _ _ OC); exact HA'3| lia| | destruct text; cbn; lia| lia| lia
                                | destruct hcrc; cbn; lia].
          pose proof (OLN _ _ _ OE) as X. destruct ex as [l|]; unfold olenA, zlength in *; lia.
      - apply (OBF _ _ _ _ SUBE OE). exact HA'1.
      - apply (OBF _ _ _ _ SUBN ON). exact HA'2.
      - apply (OBF _ _ _ _ SUBC OC). exact HA'3. }
    (* ---- its ranges ---- *)
    assert (HRG : ZtRepA.head_rangesA HA' (hid, gh)
                  = hdr_rngsA (osomeA ex) (osomeA nm) (osomeA cm) (A + 16) exa (olenA ex) nma (olenA nm) cma (olenA cm)).
    { unfold ZtRepA.head_rangesA, hdr_rngsA, gh, a8A_gzh. cbv beta iota. cbn [gzh_extra gzh_name gzh_comment]. rewrite HA'0.
      unfold ZtRepA.obuf_rangeA. rewrite HA'1, HA'2, HA'3. change (Z.of_N SIZEOF_gz_header) with 80.
      destruct ex, nm, cm; reflexivity. }
    assert (SOME : forall o, osomeA o = true -> o <> None) by (intros [l|] E; [discriminate| discriminate E]).
    (* the blocks: qc ++ qn ++ qe ++ [hb], each q empty or one block *)
    assert (RAPP : forall q1 b1 q2 b2 q3 a1 n1 a2 n2, pre = q1 ++ b1 :: q2 ++ b2 :: q3 ->
                     ab3_addr b1 <= a1 -> a1 + n1 <= ab3_addr b1 + ab3_size b1 ->
                     ab3_addr b2 <= a2 -> a2 + n2 <= ab3_addr b2 + ab3_size b2 -> 0 <= n1 -> 0 <= n2 ->
                     rapA a1 n1 a2 n2 /\ rapA a2 n2 a1 n1).
    { intros q1 b1 q2 b2 q3 a1 n1 a2 n2 E X1 Y1 X2 Y2 N1 N2.
      pose proof (pre_apart_genA F RNG s pre LA2 LBL m q1 b1 q2 b2 q3 HP E) as D. unfold rapA. lia. }
    assert (RN : ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA' (hid, gh))).
    { rewrite HRG. pose proof (OLN _ _ _ OE). pose proof (OLN _ _ _ ON). pose proof (OLN _ _ _ OC).
      apply hdr_rngs_apartA; [lia| lia| lia| | |].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qe ex exa HP AOK SUBE OE (SOME _ E)) as (be & -> & _ & Ee & Se & _).
        refine (proj1 (RAPP (qc ++ qn) be [] (p, A, 96) [] exa (olenA ex) (A + 16) 80 _ _ _ _ _ _ _));
          [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia| lia].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qn nm nma HP AOK SUBN ON (SOME _ E)) as (bn & -> & _ & En & Sn & _).
        split.
        + refine (proj1 (RAPP qc bn qe (p, A, 96) [] nma (olenA nm) (A + 16) 80 _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia| lia].
        + intros E'. destruct (obufA_facts F RNG s pre LA2 LBL m qe ex exa HP AOK SUBE OE (SOME _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP qc bn [] be [(p, A, 96)] nma (olenA nm) exa (olenA ex) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qc cm cma HP AOK SUBC OC (SOME _ E)) as (bc & -> & _ & Ec & Sc & _).
        split; [| split].
        + refine (proj1 (RAPP [] bc (qn ++ qe) (p, A, 96) [] cma (olenA cm) (A + 16) 80 _ _ _ _ _ _ _));
            [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
            | lia| lia].
        + intros E'. destruct (obufA_facts F RNG s pre LA2 LBL m qe ex exa HP AOK SUBE OE (SOME _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP [] bc qn be [(p, A, 96)] cma (olenA cm) exa (olenA ex) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
        + intros E'. destruct (obufA_facts F RNG s pre LA2 LBL m qn nm nma HP AOK SUBN ON (SOME _ E'))
            as (bn & -> & _ & En & Sn & _).
          refine (proj1 (RAPP [] bc [] bn (qe ++ [(p, A, 96)]) cma (olenA cm) nma (olenA nm) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia]. }
    assert (RIB : ZtLawsA.ranges_in_blocksA (ZtRepA.head_rangesA HA' (hid, gh)) pre).
    { rewrite HRG. eapply hdr_rngs_inA; [exact INH| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| | |].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qe ex exa HP AOK SUBE OE (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qn nm nma HP AOK SUBN ON (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (obufA_facts F RNG s pre LA2 LBL m qc cm cma HP AOK SUBC OC (SOME _ E)) as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia]. }
    assert (BAP : ZtLawsA.blocks_apartA pre LA2).
    { intros b1 b2 H1' H2'. exact (pre_old_apartA F RNG s pre LA2 LBL m b1 b2 HP H1' H2'). }
    (* ---- the new table (hd_new, LU_NEW_HEAD_A) ---- *)
    exists HA'. split; [exact HA'0|]. split; [exact HID0|].
    split; [exact (NEW_HEAD LibRepFullA.rep_lawsA_full m d ps LA2 LBL pre HA2 HA' gh LXd AGR HR RN RIB BAP)|].
    rewrite HD1. split; [rewrite map_app, in_app_iff; right; left; reflexivity|].
    split; [apply hd_lookup_snocA; exact NIH|].
    unfold zt_new_head. cbn [snd zt_ibufs]. exact NIB.
  Qed.
End A8NH.
