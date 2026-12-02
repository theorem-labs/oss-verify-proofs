(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. r0. BY             's YES (after printed       ), ON ITS FOUR TERMS, as       's A8_nhA.
   Orig/DUA/Sp/A18_nhA.v: THE CODE-FREE HELPERS OF        's PATCHED ARM 18 TEXTS THAT ONLY ARM 18's TAIL CALLS.
   The three sources are BEHIND A RED at the no-patch image (their Requires of the patched A_defcopyA and the
   missing A_tr_18A); none of them is edited or laid. No code address, no register, no frame offset and no
   image-derived numeral is named here.
   VERBATIM RANGES (made by                       from the spec                                ; every byte kept
   but the listed module paths):
   - Orig/DUA/Sp/A_hdrTA.v 9dd193011cc4ddebc76ab921f0da93cf l.59-350: [h18A_hcells], [h18A_hcells_size],
     [h18A_fill_preA], [h18A_fill_postA] (cell recasts), [gzh_cellsA_H18], [lrx_tA], [tfp_ibuf_put_freshA],
     [a18A_newheadA] (hd_new's record over the grown arena, by the Section hypothesis NEW_HEAD :
     ZtLawsA.LU_NEW_HEAD_A, a law of the representation: Orig/DUA/LuNewHeadA discharges it).
   - Orig/DUA/Sp/A_hdrX2A.v 9e93d08fae1ab8712f6b84955f99099f l.63-82: [cap_if_obufA], [le4_of_bytesA].
   - Orig/DUA/Sp/A_hdrXA.v 7aa2a5508e03675119ec72aae529c253 l.51-105: [lrx_ihdrA].
   EVERY CHANGED PATH: `A8_tailA.hd_update_freshA` -> `OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Orig.DUA.ZtLawsPfA.
   hd_update_freshA` (1) ; every other `A8_tailA.` -> `A8_nhA.` (      's twin of the patched A8_tailA's helpers:
   rw_cells_atA, obufA_facts, olenA, in_pre_pay_arenaA, hdr_rngsA, rapA, pre_apart_genA, hdr_rngs_apartA,
   hdr_rngs_inA, pre_old_apartA) ; `A_tr_18A.cap_ifA` -> `ASegKitA.cap_ifA` (the same definition at the no-patch kit).
   NOT VERBATIM: the import block = A_hdrTA's l.9-58 without its Requires of A_defcopyA, A_tr_18A, A_hdrBA, plus
   the Requires of A8_nhA, ASegKitA, Lib.PropExec, LibA.Shadow.
   NOT COPIED (the lead's term (b)): the four helpers that name dsl.c's ihdr record by its DATA address
   (AddrA.d_ihdr): ihdr_cells_C4A, ihdr_cells_CBA (A_hdrX2A l.84-107), spine_strs_below_ihdrA, minvo_ihdrA (A_hdrXA
   l.107-294): they stand in my tail-side text Orig/DUA/Sp/A18_ihA.v, said there.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ):         D17b/DUA/Sp/A18_nhA through relabel_a1 + repath_a1
   (               ; no image literal) and                     (                       ;       's UBSan-domain rule):
   the Require of D17b.DU.Sp.U_header -> D17b.DUA.Tr2.Sp.A18_uhdrA (my     helper; this text uses none of its names) +
   D17b.DU.Tr2.Sp.ZtLawsPfU; the Require of D17b.DslSpec.LibRepU (unbuilt in      ) -> D17b.DU.Tr2.LibRepP, and its one
   use LibRepU.zi_ib_update_in -> DU.Tr2.LibRepP.zi_ib_update_in (                  the same statement). No other edit;
   NO statement change. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A18_uhdrA.   (*               helper for         U_header (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require ZtLawsPfU.   (*           ib_lookup_update_same (placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require LibRepP.   (*                 , the UBSan-domain LibRepU ->       's r2 DU twin, as A_hdrKA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitTD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_armexitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_hdrMA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hdrKA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation zeros n := (repeat (Z_to_bv 8 0) n).
#[local] Abbreviation obuf_of := (fun (ok : bool) (n : N) => if ok then Some (repeatN n 0) else None).
#[local] Abbreviation cap_of := (fun (ok : bool) (n : N) => if ok then Z.of_N n else 0).

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_nhA ASegKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.

(* ===================================================================== *)
(** ** The header struct dsl.c fills (op_inf_header's six fields)          *)
(* ===================================================================== *)
(** text, pad, time, xflags, os, extra, extra_len, extra_max, name, name_max, pad, comment, comm_max, hcrc, done, pad *)
Definition h18A_hcells (ex emx nz nmx cz cmx : Z) : list cell :=
  [C4 (wz 0); CB 4 z4bA; C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz ex);
   C4 (wz 0); C4 (wz emx); C8 (wz nz); C4 (wz nmx); CB 4 z4bA; C8 (wz cz);
   C4 (wz cmx); C4 (wz 0); C4 (wz 0); CB 4 z4bA].

Lemma h18A_hcells_size : forall ex emx nz nmx cz cmx, Z.of_nat (cells_size (h18A_hcells ex emx nz nmx cz cmx)) = 80.
Proof. intros. reflexivity. Qed.

Section Cells.
  Context {rc : runConstT}.

  (** dsl_zalloc's zeroed 80 bytes in tr_H11A's shape *)
  Lemma h18A_fill_preA : forall m hb, rw_cells psegs m hb [CB 80 (zeros 80)] ->
    rw_cells psegs m hb [CB 24 (zeros 24); C8 (wz 0); CB 4 (zeros 4); C4 (wz 0); C8 (wz 0); C4 (wz 0); CB 4 (zeros 4);
                         C8 (wz 0); C4 (wz 0); CB 12 (zeros 12)].
  Proof.
    intros m hb H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - cbn. repeat split; reflexivity.
    - cbn [cells_bytes cbytes]. rewrite !le8_zeroA, !le4_zeroA. cbn [repeat app]. reflexivity.
  Qed.

  (** ... and after tr_H11A's stores, as the struct's fields *)
  Lemma h18A_fill_postA : forall m hb ep emx np nmx cp cmx,
    rw_cells psegs m hb [CB 24 (zeros 24); C8 (wz ep); CB 4 (zeros 4); C4 (wz emx); C8 (wz np); C4 (wz nmx);
                         CB 4 (zeros 4); C8 (wz cp); C4 (wz cmx); CB 12 (zeros 12)] ->
    rw_cells psegs m hb (h18A_hcells ep emx np nmx cp cmx).
  Proof.
    intros m hb ep emx np nmx cp cmx H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact H| | | reflexivity].
    - unfold h18A_hcells, z4bA. cbn. repeat split; reflexivity.
    - unfold h18A_hcells, z4bA. cbn [cells_bytes cbytes]. rewrite !le8_zeroA, !le4_zeroA. cbn [repeat app]. reflexivity.
  Qed.

  (** the struct's fields are ZtRepA's view of dsl.c's record *)
  Lemma gzh_cellsA_H18 : forall m HA id s (ex emx nz nmx cz cmx : Z) (eo no co : option (list Z)),
    rw_cells psegs m s (h18A_hcells ex emx nz nmx cz cmx) ->
    0 < s -> s mod 8 = 0 -> s + 2^8 <= 2^64 ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) eo ex -> ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) no nz ->
    ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) co cz ->
    0 <= emx < 2^32 -> 0 <= nmx < 2^32 -> 0 <= cmx < 2^32 ->
    ZtRepA.gzh_cellsA m HA id s (mkGZH 0 0 0 0 eo 0 emx no nmx co cmx 0 0).
  Proof.
    intros m HA id s ex emx nz nmx cz cmx eo no co HF S0 S8 SB OE ON OC EMR NMR CMR.
    unfold ZtRepA.gzh_cellsA. cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra gzh_extra_len gzh_extra_max gzh_name
                                   gzh_name_max gzh_comment gzh_comm_max gzh_hcrc gzh_done].
    split; [lia|]. split; [lia|]. split; [lia|]. exists ex, nz, cz.
    split; [exact OE|]. split; [exact ON|]. split; [exact OC|].
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 0 _ _ eq_refl) as F0. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 2 _ _ eq_refl) as F8.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 3 _ _ eq_refl) as F16. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 4 _ _ eq_refl) as F20.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 5 _ _ eq_refl) as F24. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 6 _ _ eq_refl) as F32.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 7 _ _ eq_refl) as F36. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 8 _ _ eq_refl) as F40.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 9 _ _ eq_refl) as F48. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 11 _ _ eq_refl) as F56.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 12 _ _ eq_refl) as F64. pose proof (A8_nhA.rw_cells_atA _ _ _ HF 13 _ _ eq_refl) as F68.
    pose proof (A8_nhA.rw_cells_atA _ _ _ HF 14 _ _ eq_refl) as F72.
    cbn [firstn h18A_hcells cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in F0, F8, F16, F20, F24, F32, F36, F40,
      F48, F56, F64, F68, F72.
    split; [exact F0|]. split; [exact F8|]. split; [exact F16|]. split; [exact F20|]. split; [exact F24|].
    split; [exact F32|]. split; [exact F36|]. split; [exact F40|]. split; [exact F48|]. split; [exact F56|].
    split; [exact F64|]. split; [exact F68|]. split; [exact F72|].
    lia.
  Qed.
End Cells.

(* ===================================================================== *)
(** ** The library across a table step                                    *)
(* ===================================================================== *)
Section LibT.
  Context {rc : runConstT}.
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** a new table whose footprint is inside the old one's, represented, with ztinv (U's U_header.lrx_t) *)
  Lemma lrx_tA : forall m (d : DS) ps LA LBL HA t', LIBX m d ps LA LBL HA -> ZtRepA.trepA m t' LA HA ->
    (forall a, ZtRepA.tfpA t' LA HA a -> ZtRepA.tfpA (d_t d) LA HA a) ->
    ZtInvU.ztinv (sd_t d t') ->
    LIBX m (sd_t d t') ps LA LBL HA.
  Proof.
    intros m d ps LA LBL HA t' (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) TR' TF ZI'.
    unfold LibRepA.librepAx. cbn [d_t d_h d_blocks sd_t].
    split; [exact ST|]. split; [split; [exact TR'| exact SL]|]. split; [exact LB|]. split; [exact PM|].
    split; [intros i a Hi HLi Hs Ht; exact (AP i a Hi HLi Hs (TF a Ht))|].
    split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI'|]]]]].
    intros i a bs Hi HBi Hs Ht. exact (BT i a bs Hi HBi Hs (TF a Ht)).
  Qed.

  (** a fresh view whose buffers are its header's own adds no range (clearedA drops each one) *)
  Lemma tfp_ibuf_put_freshA : forall t LA HA id g (b : ibufs),
    ~ In id (map fst (zt_ibufs t)) -> hd_lookup (zt_heads t) id = g ->
    ib_extra b = gzh_extra g -> ib_name b = gzh_name g -> ib_comm b = gzh_comment g ->
    forall a, ZtRepA.tfpA (zt_set_ibufs t (ib_update (zt_ibufs t) id b)) LA HA a -> ZtRepA.tfpA t LA HA a.
  Proof.
    intros t LA HA id g b NI HG E1 E2 E3 a [Ha|(r & Hr & Ra)]; [left; exact Ha| right]. exists r. split; [| exact Ra].
    unfold ZtRepA.trep_rangesA in *. cbn [zt_set_ibufs zt_ibufs zt_heads] in Hr.
    apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr| right].
    apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left| right; exact Hr].
    apply in_flat_map in Hr. destruct Hr as ([k v] & He & Hr). apply DU.Tr2.LibRepP.zi_ib_update_in in He.
    destruct He as [(-> & ->)|He].
    - exfalso. unfold ZtRepA.view_rangesA in Hr. cbn [zt_set_ibufs zt_heads] in Hr. rewrite HG, E1, E2, E3 in Hr.
      destruct (gzh_extra g), (gzh_name g), (gzh_comment g); cbn in Hr; exact Hr.
    - apply in_flat_map. exists (k, v). split; [exact He|].
      unfold ZtRepA.view_rangesA in *. cbn [zt_set_ibufs zt_heads] in Hr. exact Hr.
  Qed.
End LibT.

Section H18T.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  (** the new header's law at the library (as arm 8's; DUA/LuNewHeadA.lu_new_headA proves it under its Section laws) *)
  Hypothesis NEW_HEAD : ZtLawsA.LU_NEW_HEAD_A ZdRepA.srep_defA ZiRepA.srep_infA.

  (** hd_new's record over the grown arena (A8_nhA.a8A_newheadA at dsl.c's inflate record): the library at the table
      with the new record, HA extended by the record's four keys *)
  Lemma a18A_newheadA : forall F RNG m0 (d0 d2 : DS) LA2 LBL ps sp frame K (d : DS) s m c pre errv (p : aptrA) A
      (eok nok cok : bool) (em nm cm : N) (exa nma cma : Z),
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv -> actx_siteA F -> (4 <= length LA2)%nat ->
    a8A_bufsA pre (p, A, 96) m (obuf_of eok em) (obuf_of nok nm) (obuf_of cok cm) exa nma cma ->
    rw_cells psegs m (A + 16) (h18A_hcells exa (cap_of eok em) nma (cap_of nok nm) cma (cap_of cok cm)) ->
    (em <= 256)%N -> (nm <= 128)%N -> (cm <= 128)%N ->
    let hid := zt_next_hid (d_t d) in
    let gh := A_hdrMA.h18A_gzh eok nok cok em nm cm in
    exists HA', HA' hid = Some (A + 16) /\ 0 < hid
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 1) (obuf_of eok em) exa
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 2) (obuf_of nok nm) nma
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 3) (obuf_of cok cm) cma
      /\ LIBX m (sd_t d (snd (zt_new_head (d_t d) gh))) ps (pre ++ LA2) LBL HA'
      /\ zt_heads (snd (zt_new_head (d_t d) gh)) = zt_heads (d_t d) ++ [(hid, gh)]
      /\ ~ In hid (map fst (zt_heads (d_t d))) /\ ~ In hid (map fst (zt_ibufs (d_t d))).
  Proof.
    intros F RNG m0 d0 d2 LA2 LBL ps sp frame K d s m c pre errv p A eok nok cok em nm cm exa nma cma
           AX AOK L4 BUFS HC EMB NMB CMB.
    cbv zeta.
    set (hid := zt_next_hid (d_t d)). set (gh := A_hdrMA.h18A_gzh eok nok cok em nm cm).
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
    { unfold zt_new_head. cbn [snd zt_heads]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtLawsPfA.hd_update_freshA. exact NIH. }
    assert (HID0 : 0 < hid) by (subst hid; lia).
    (* ---- the new blocks ---- *)
    destruct BUFS as (qe & qn & qc & EPRE & OE & ON & OC).
    assert (INH : In (p, A, 96) pre)
      by (rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
    assert (SUBE : forall b, In b qe -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBN : forall b, In b qn -> In b pre)
      by (intros b Hb; rewrite EPRE; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SUBC : forall b, In b qc -> In b pre) by (intros b Hb; rewrite EPRE; apply in_or_app; left; exact Hb).
    destruct (hdr_factsA AI F RNG s pre LA2 LBL m p A HP INH) as (HA16 & HTOP & H16 & _).
    (* ---- HA': HA2 plus the new id's keys ---- *)
    set (HA' := fun k => if k =? hid then Some (A + 16)
                         else if k =? ZtRepA.hkeyA hid 1 then (if eok then Some exa else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 2 then (if nok then Some nma else HA2 k)
                         else if k =? ZtRepA.hkeyA hid 3 then (if cok then Some cma else HA2 k)
                         else HA2 k).
    assert (HA'0 : HA' hid = Some (A + 16)) by (unfold HA'; rewrite Z.eqb_refl; reflexivity).
    assert (HA'1 : HA' (ZtRepA.hkeyA hid 1) = if eok then Some exa else HA2 (ZtRepA.hkeyA hid 1)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 1) hid)) by (unfold ZtRepA.hkeyA; lia). rewrite Z.eqb_refl.
      reflexivity. }
    assert (HA'2 : HA' (ZtRepA.hkeyA hid 2) = if nok then Some nma else HA2 (ZtRepA.hkeyA hid 2)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 2) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (HA'3 : HA' (ZtRepA.hkeyA hid 3) = if cok then Some cma else HA2 (ZtRepA.hkeyA hid 3)).
    { unfold HA'. rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) hid)) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 1))) by (unfold ZtRepA.hkeyA; lia).
      rewrite (proj2 (Z.eqb_neq (ZtRepA.hkeyA hid 3) (ZtRepA.hkeyA hid 2))) by (unfold ZtRepA.hkeyA; lia).
      rewrite Z.eqb_refl. reflexivity. }
    assert (AGR : forall k, k <> hid -> k <> ZtRepA.hkeyA hid 1 -> k <> ZtRepA.hkeyA hid 2 -> k <> ZtRepA.hkeyA hid 3 ->
                    HA' k = HA2 k).
    { intros k N0 N1 N2 N3. unfold HA'. rewrite (proj2 (Z.eqb_neq k hid) N0), (proj2 (Z.eqb_neq k _) N1),
        (proj2 (Z.eqb_neq k _) N2), (proj2 (Z.eqb_neq k _) N3). reflexivity. }
    (* ---- the buffers' representation ---- *)
    assert (OBP : forall q (ok : bool) n a key, obufA q (obuf_of ok n) a m -> HA' key = (if ok then Some a else HA2 key) ->
                    ZtRepA.obuf_ptrA HA' key (obuf_of ok n) a).
    { intros q [|] n a key OB HK; [exact HK| exact (proj2 OB)]. }
    assert (OBF : forall q (ok : bool) n a key, (forall b, In b q -> In b pre) -> obufA q (obuf_of ok n) a m ->
                    HA' key = (if ok then Some a else HA2 key) -> ZtRepA.obuf_cellsA m (pre ++ LA2) HA' key (obuf_of ok n)).
    { intros q [|] n a key SUB OB HK; [| exact I].
      destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m q (Some (repeatN n 0)) a HP AOK SUB OB ltac:(discriminate))
        as (b & Eq & Hb & Ea & Sb & B0 & BT).
      destruct OB as (pb & Ab & Eq' & Ea' & RC & BY & LN). exists a. split; [exact HK|].
      pose proof (@ATOP_hi rc) as AH. unfold A8_nhA.olenA, zlength in *.
      split; [exists b; split; [apply A8_nhA.in_pre_pay_arenaA; [exact Hb| exact L4]| split; [exact Ea| lia]]|].
      split; [rewrite Ea'; exact RC|]. split; [lia|]. split; [lia|]. split; [lia| exact BY]. }
    assert (OLN : forall q o a, obufA q o a m -> 0 <= A8_nhA.olenA o <= 256).
    { intros q [l|] a OB; [destruct OB as (_ & _ & _ & _ & _ & _ & LN); unfold A8_nhA.olenA, zlength in *; lia|
                           unfold A8_nhA.olenA; lia]. }
    assert (OBP1 : ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 1) (obuf_of eok em) exa) by exact (OBP _ _ _ _ _ OE HA'1).
    assert (OBP2 : ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 2) (obuf_of nok nm) nma) by exact (OBP _ _ _ _ _ ON HA'2).
    assert (OBP3 : ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 3) (obuf_of cok cm) cma) by exact (OBP _ _ _ _ _ OC HA'3).
    (* ---- the new header's representation ---- *)
    assert (HR : ZtRepA.head_repA m (pre ++ LA2) HA' (hid, gh)).
    { unfold ZtRepA.head_repA. split; [exact HID0|]. split; [| split; [| split]].
      - exists (A + 16). split; [exact HA'0|]. split.
        + exists (p, A, 96). split; [apply A8_nhA.in_pre_pay_arenaA; [exact INH| exact L4]|].
          change (Z.of_N SIZEOF_gz_header) with 80. unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
        + unfold gh, A_hdrMA.h18A_gzh. pose proof (@ATOP_hi rc) as AH.
          eapply gzh_cellsA_H18; [exact HC| lia| clear - H16; Z.div_mod_to_equations; lia| lia
                                 | exact OBP1| exact OBP2| exact OBP3
                                 | destruct eok; lia| destruct nok; lia| destruct cok; lia].
      - exact (OBF _ _ _ _ _ SUBE OE HA'1).
      - exact (OBF _ _ _ _ _ SUBN ON HA'2).
      - exact (OBF _ _ _ _ _ SUBC OC HA'3). }
    (* ---- its ranges ---- *)
    assert (HRG : ZtRepA.head_rangesA HA' (hid, gh)
                  = A8_nhA.hdr_rngsA eok nok cok (A + 16) exa (A8_nhA.olenA (obuf_of eok em)) nma
                      (A8_nhA.olenA (obuf_of nok nm)) cma (A8_nhA.olenA (obuf_of cok cm))).
    { unfold ZtRepA.head_rangesA, A8_nhA.hdr_rngsA, gh, A_hdrMA.h18A_gzh. cbv beta iota.
      cbn [gzh_extra gzh_name gzh_comment]. rewrite HA'0.
      unfold ZtRepA.obuf_rangeA. rewrite HA'1, HA'2, HA'3. change (Z.of_N SIZEOF_gz_header) with 80.
      destruct eok, nok, cok; reflexivity. }
    assert (SOME : forall (ok : bool) n, ok = true -> obuf_of ok n <> None) by (intros [|] n E; [discriminate| discriminate E]).
    assert (RAPP : forall q1 b1 q2 b2 q3 a1 n1 a2 n2, pre = q1 ++ b1 :: q2 ++ b2 :: q3 ->
                     ab3_addr b1 <= a1 -> a1 + n1 <= ab3_addr b1 + ab3_size b1 ->
                     ab3_addr b2 <= a2 -> a2 + n2 <= ab3_addr b2 + ab3_size b2 -> 0 <= n1 -> 0 <= n2 ->
                     A8_nhA.rapA a1 n1 a2 n2 /\ A8_nhA.rapA a2 n2 a1 n1).
    { intros q1 b1 q2 b2 q3 a1 n1 a2 n2 E X1 Y1 X2 Y2 N1 N2.
      pose proof (A8_nhA.pre_apart_genA AI F RNG s pre LA2 LBL m q1 b1 q2 b2 q3 HP E) as D. unfold A8_nhA.rapA. lia. }
    assert (RN : ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA' (hid, gh))).
    { rewrite HRG. pose proof (OLN _ _ _ OE). pose proof (OLN _ _ _ ON). pose proof (OLN _ _ _ OC).
      apply A8_nhA.hdr_rngs_apartA; [lia| lia| lia| | |].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qe _ exa HP AOK SUBE OE (SOME _ _ E))
          as (be & -> & _ & Ee & Se & _).
        refine (proj1 (RAPP (qc ++ qn) be [] (p, A, 96) [] exa (A8_nhA.olenA (obuf_of eok em)) (A + 16) 80 _ _ _ _ _ _ _));
          [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
          | lia| lia].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qn _ nma HP AOK SUBN ON (SOME _ _ E))
          as (bn & -> & _ & En & Sn & _).
        split.
        + refine (proj1 (RAPP qc bn qe (p, A, 96) [] nma (A8_nhA.olenA (obuf_of nok nm)) (A + 16) 80 _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia| lia].
        + intros E'. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qe _ exa HP AOK SUBE OE (SOME _ _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP qc bn [] be [(p, A, 96)] nma (A8_nhA.olenA (obuf_of nok nm)) exa
                            (A8_nhA.olenA (obuf_of eok em)) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qc _ cma HP AOK SUBC OC (SOME _ _ E))
          as (bc & -> & _ & Ec & Sc & _).
        split; [| split].
        + refine (proj1 (RAPP [] bc (qn ++ qe) (p, A, 96) [] cma (A8_nhA.olenA (obuf_of cok cm)) (A + 16) 80
                            _ _ _ _ _ _ _));
            [rewrite EPRE, <- app_assoc; reflexivity| lia| lia| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia
            | lia| lia].
        + intros E'. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qe _ exa HP AOK SUBE OE (SOME _ _ E'))
            as (be & -> & _ & Ee & Se & _).
          refine (proj1 (RAPP [] bc qn be [(p, A, 96)] cma (A8_nhA.olenA (obuf_of cok cm)) exa
                            (A8_nhA.olenA (obuf_of eok em)) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia].
        + intros E'. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qn _ nma HP AOK SUBN ON (SOME _ _ E'))
            as (bn & -> & _ & En & Sn & _).
          refine (proj1 (RAPP [] bc [] bn (qe ++ [(p, A, 96)]) cma (A8_nhA.olenA (obuf_of cok cm)) nma
                            (A8_nhA.olenA (obuf_of nok nm)) _ _ _ _ _ _ _));
            [rewrite EPRE; reflexivity| lia| lia| lia| lia| lia| lia]. }
    assert (RIB : ZtLawsA.ranges_in_blocksA (ZtRepA.head_rangesA HA' (hid, gh)) pre).
    { rewrite HRG. eapply A8_nhA.hdr_rngs_inA; [exact INH| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| | |].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qe _ exa HP AOK SUBE OE (SOME _ _ E))
          as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qn _ nma HP AOK SUBN ON (SOME _ _ E))
          as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia].
      - intros E. destruct (A8_nhA.obufA_facts AI F RNG s pre LA2 LBL m qc _ cma HP AOK SUBC OC (SOME _ _ E))
          as (b & -> & Hb & Eb & Sb & _).
        exists b. split; [exact Hb| lia]. }
    assert (BAP : ZtLawsA.blocks_apartA pre LA2).
    { intros b1 b2 H1' H2'. exact (A8_nhA.pre_old_apartA AI F RNG s pre LA2 LBL m b1 b2 HP H1' H2'). }
    (* ---- the new table (hd_new, LU_NEW_HEAD_A) ---- *)
    exists HA'. split; [exact HA'0|]. split; [exact HID0|].
    split; [exact OBP1|]. split; [exact OBP2|]. split; [exact OBP3|].
    split; [exact (NEW_HEAD LibRepFullA.rep_lawsA_full m d ps LA2 LBL pre HA2 HA' gh LXd AGR HR RN RIB BAP)|].
    split; [exact HD1|]. split; [exact NIH| exact NIB].
  Qed.
End H18T.

(** a buffer's pointer is 0 exactly when it is not granted: dsl.c's clamp (p ? cap : 0) is the record's cap *)
Lemma cap_if_obufA : forall {rc : runConstT} q (ok : bool) (n : N) a m, obufA q (obuf_of ok n) a m ->
  (ok = true -> a <> 0) -> ASegKitA.cap_ifA a (Z.of_N n) = cap_of ok n.
Proof.
  intros rc q [|] n a m OB NZ; unfold ASegKitA.cap_ifA.
  - rewrite (proj2 (Z.eqb_neq a 0) (NZ eq_refl)). reflexivity.
  - destruct OB as (_ & ->). reflexivity.
Qed.

(** four little-endian bytes, read as a word and written back as four *)
Lemma le4_of_bytesA : forall bs : list byte, length bs = 4%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.le4, le_bytes_to_word.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bytes_le_to_Z_bound bs) as HR.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as H0. rewrite HL in HR.
  change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite Z_to_bv_unsigned, bv_wrap_small by (unfold bv_modulus; lia). rewrite <- HL.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.Z_to_le_bytes_to_Z.
Qed.

Section LibI.
  Context {rc : runConstT}.
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the library after dsl.c rewrote its ihdr record (U's U_header.lrx_ihdr): bytes outside ihdr kept *)
  Lemma lrx_ihdrA : forall m m' (d : DS) ps LA LBL HA id, LIBX m d ps LA LBL HA -> ZtLawsA.ihdr_apartA LA ->
      (forall a, in_ablk3 LBL a -> ~ LibRepA.ihdr_rangeA a) ->
      (forall a, in_ablk3 (lib_arenaA LA) a \/ in_ablk3 LBL a -> 0 <= a < 2^64) ->
      In id (map fst (zt_heads (d_t d))) -> ZtRepA.ihdr_repA m' (zt_set_ihdr (d_t d) id) HA ->
      (forall a, 0 <= a < 2^64 -> ~ LibRepA.ihdr_rangeA a ->
         m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
      In id (map fst (zt_ibufs (d_t d))) ->
      LIBX m' (sd_t d (zt_set_ihdr (d_t d) id)) ps LA LBL HA.
  Proof.
    intros m m' d ps LA LBL HA id (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT) IAP LBA RNGA Hid IH FR HV.
    pose proof (A_hdrKA.ztinvA_set_ihdr d id ZI (fun _ => HV)) as ZI'.
    pose proof LibRepFullA.rep_lawsA_full as (SDF & SIF & _ & _ & _ & TFP & _).
    assert (FRB : forall a, 0 <= a < 2^64 -> ~ LibRepA.ihdr_rangeA a -> m' (Mem.wa a) = m (Mem.wa a))
      by (intros a Ra Na; exact (proj1 (FR a Ra Na))).
    unfold LibRepA.librepAx. cbn [d_t d_h d_blocks sd_t].
    split; [| split; [split| split; [exact LB| split; [exact PM| split; [|
      split; [exact HL| split; [exact H16| split; [exact P16| split; [exact DW| split; [exact ZI'|]]]]]]]]]].
    - destruct ST as [((armed & AR & C0) & (w1 & C1) & (w2 & C2) & (w3 & C3) & (w4 & C4)) FA].
      unfold LibRepA.statics_cellsA, LibRepA.fa_ready1A in *.
      split; [split; [exists armed; split; [exact AR|]| split; [exists w1| split; [exists w2| split; [exists w3| exists w4]]]]|];
        (eapply LibRepAP.rw_cells_keepA; [eassumption|]; intros a Ra Ha; apply FRB; [exact Ra|];
         unfold LibRepA.ihdr_rangeA; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia).
    - eapply ZtLawsPfA.trepA_set_ihdr_ok; [exact TR| exact IAP| exact Hid| exact IH|]. intros a Ra (Ha & Hn).
      apply FR; [exact Ra| exact Hn].
    - intros i Hi. pose proof (SL i Hi) as SR.
      eapply (LibRepAP.slot_repA_frame ZdRepA.srep_defA ZiRepA.srep_infA SDF SIF); [exact SR|].
      intros a Ra Ha. apply FR; [exact Ra|].
      destruct SR as (_ & _ & R). unfold LibRepA.slot_fpA in Ha.
      assert (SHN : forall a', in_ablk3 (lib_arenaA LA) a' \/ in_ablk3 LBL a' -> ~ LibRepA.ihdr_rangeA (shadow_of a')).
      { intros a' Ha' Hih. pose proof (RNGA a' Ha') as R'. unfold LibRepA.ihdr_rangeA, shadow_of, SHB in Hih.
        rewrite Z.shiftr_div_pow2 in Hih by lia. change (2 ^ 3) with 8 in Hih. Z.div_mod_to_equations. lia. }
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st]|]; try contradiction.
      + destruct R as (_ & _ & IL). intros Hih. apply (IAP a); [| exact Hih].
        eapply LibRepAP.in_lib_arenaA_bytes; [exact IL| exact Ha].
      + destruct R as (_ & _ & IL). intros Hih. apply (IAP a); [| exact Hih].
        eapply LibRepAP.in_lib_arenaA_bytes; [exact IL| exact Ha].
      + destruct R as (IL & _). destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
        * intros Hih. apply (IAP a); [| exact Hih]. eapply LibRepAP.in_lib_arenaA_strm; [exact IL| exact Hs].
        * exact (LBA a (LibRepAP.fp_blksA_in _ _ _ _ Hb)).
        * apply SHN. left. eapply LibRepAP.in_lib_arenaA_strm; [exact IL| exact Hs].
        * apply SHN. right. exact (LibRepAP.fp_blksA_in _ _ _ _ Hb).
      + destruct R as (IL & _). destruct Ha as [[Hs|Hb]|(a' & [Hs|Hb] & ->)].
        * intros Hih. apply (IAP a); [| exact Hih]. eapply LibRepAP.in_lib_arenaA_strm; [exact IL| exact Hs].
        * exact (LBA a (LibRepAP.fp_blksA_in _ _ _ _ Hb)).
        * apply SHN. left. eapply LibRepAP.in_lib_arenaA_strm; [exact IL| exact Hs].
        * apply SHN. right. exact (LibRepAP.fp_blksA_in _ _ _ _ Hb).
    - intros i a Hi HLi Hs Ht. exact (AP i a Hi HLi Hs Ht).
    - intros i a bs Hi HBi Hs Ht. exact (BT i a bs Hi HBi Hs Ht).
  Qed.
End LibI.
