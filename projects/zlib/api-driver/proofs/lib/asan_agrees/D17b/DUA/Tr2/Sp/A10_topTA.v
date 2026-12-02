(*                         (helper of row A_A10, owner               ;                                 ;           's OK
         ): the r2 text, from           's e12 base          of the 11-15 ASan         D17b/DUA/Sp/A10_topTA.v, over W2's
   published walks (        's A10_segA2           a10o_s7 .. a10o_s12) through the front A10_segA           HEADER MAP (11-15
   -> r2; register / frame slot):
   - THE A10_T STATE (W2's a10o_s7 start = A10_topCA.p10o_callA's r2 continuation,                    ): s2 = fl (11-15: pv),
     s3 = pv (fl), s4 = the op index 10 (s5), s5 = shadow(pv + 24) (s9), s6 = rc (s6), s7 = shadow(FB) (s7), s8 = cap (s8),
     s9 = V + 576 (shadow(pv + 24)), s10 = V (a free binder s10), s11 = V + 192 (V); a4 a free binder (n_in); NO s10 binder.
   - THE SCRATCH RECORD X4 (r2 ArmStmtA.ascrA, 11 words 112 .. 176, 248, 424): 136 / 144 / 152 / 160 / 168 / 176 = shadow(pv),
     pv + 24, n_in, pv + 8, shadow(pv + 32), shadow(pv + 8); 248 = pv + 32; 424 = the parked op index (11-15: word 496).
   - frame words read: the six at 136 (11-15: 224 / 240 / 496), 248, 424; the shadow base at 456 (11-15: 512); the scratch
     auipc base at 472 = AddrA.p_target_run__51c, whose + 28 is AddrA.d_sc_out (sc_out; 11-15: the frame word 448).
   - THE POST: A_tr_closeA.arm_clampQA .. s0 (no s10; r2 arm_regs8A: s8 = the result, s6 = SHB, s4 = the op index back).
   - A10_topCA.shz0_gran10 (11-15 import) -> the placed A20_kitPA.shz0_gran20, the same statement (as          's A20_topTA).
   Statements of the walks follow W2's; the model step A10_modelA.p10A_tailM and every site call are the 11-15 text's.
       (proof only): whole-context lias run over `clear -` lists; endR_of_mfA's premises one bullet each; p10o_tailA's
   Qed (2.15 s u) cut: its proof after the counters note is the NEW lemma p10o_tailA_rest, whose statement is the proof
   state there (printed by a Show      ; image numerals as AddrA names / addr! (AddrA.<symbol> + offset)), and p10o_tailA
   ends with `exact (p10o_tailA_rest ..)`. *)
(* r2 (      ,           ) = r1 with the last sentence changed: the result value is named in the clamp intro and its range is
   shown before it (r1: an underscore; the build ran out of memory there, tqo). Nothing else is changed.
          (G2 piece 4): ARM 10 [def_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run), THE TOP's
   TAIL: from the tail entry A10_T (target_run + 0x3f84, after the inlined dsl_hset) to the clamp entry
   target_run + 0x58e8, at       's phase invariant; the post is       's A_tr_closeA.arm_clampQA (the arm's raw
   result in s6, the op index back in s5). SPECULATIVE AND UNREAD.
   THIS IS THE PATCHED                             (      ; the mover's twin                       43355428) RESTATED
   FOR THE INLINED ARM. WHAT DIFFERS:
   (1) NO dsl_step FRAME, NO FAKE FRAME OF ITS OWN, NO ARM EXIT: the context is F; sp = ac_sp F - 704; the frame is
       target_run's whole frame at the scratch record X4 the call part left (A10_topCA.p10o_callA's continuation,
       word for word). The twin's last part (dsl_step's frame F', exit_frame20, A_copyTA.exit_frameA with FREL /
       RTMS / AFLAG) is GONE: the walk ends at the clamp entry and gives       's post by its arm_clampQ_introA
       over A_copyTA.endR_of_mfA. For that the statement takes the locals `afkA F m0` at the invariant's base
       memory and `ac_sp F = ac_s1 F + A_TRF_SIZE`.
   (2) THE WALKS ARE THE ORIGINAL's: a10o_s7 (it PARKS THE OP INDEX in the frame's scratch word 496: the frame after
       it by       's AFrameWA.aframe_set496A, the invariant by       's A8_axA.ax8A_wrW), a10o_s8, a10o_s9 (it
       reloads the shadow base from the frame's word 512), a10o_s10, a10o_s11, a10o_s12 (r8: any rc, any last
       shadow byte of the switch table that a shz allows).
   (3) the sites' two free-slot premises are the contract's (actx_okA's SMF0 / SMF3).
   LOCAL COPIES, marked TO BE REPLACED BY       's ATopKitA's (the lead's ruling): `cnt_lineA`, `cnt_lineA_len`,
   `cnt_lineA_bytes`, `keep_cells20`, `vnote_dA_keep20` (the mover's twin                                l.90-121,
   l.151-158, word for word but the two names of the patched A_infoA are cited from ATopKitA).
   The lines not named above are the twin's, spliced by line range. No Admitted, no axiom, no Parameter. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo A_notemsgS A_kcurDS RelroLawsA A10_segA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_kcurS ArmFrameA A_copyTA A8_tailA A_libfullA ArmKit25A A_ksiteA A_refileA A_noteKeepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA A20_kitPA.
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
Ltac zl10t := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
Definition HIDE10t (P : Prop) : Prop := P.
Ltac hide10t H := let T := type of H in change (HIDE10t T) in H.

(** arm 10's note line (the model's text, A10_modelA.p10A_tailM) *)
Definition dpush_lineA (wb flush inn cap rc left : Z) : list Z :=
  s"def_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rc ++ s" left=" ++ udecZ left ++ nl.
Lemma dpush_line_lenA : forall wb flush inn cap rc left, 1 <= zlength (dpush_lineA wb flush inn cap rc left) <= 239.
Proof.
  intros. unfold dpush_lineA, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (A_copyTA.sdecZ_lengthCT wb) as L1. pose proof (A_copyTA.sdecZ_lengthCT flush) as L2.
  pose proof (A_copyTA.udecZ_lengthCT inn) as L3. pose proof (A_copyTA.udecZ_lengthCT cap) as L4.
  pose proof (A_copyTA.sdecZ_lengthCT rc) as L5. pose proof (A_copyTA.udecZ_lengthCT left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rc). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dpush_line_bytesA : forall wb flush inn cap rc left,
  Forall (fun ch => 0 <= ch < 256) (dpush_lineA wb flush inn cap rc left).
Proof.
  intros. unfold dpush_lineA, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the arm's result: 0 for Z_OK and Z_STREAM_END, else 1 *)
Lemma push_res_eq10 : forall rcv,
  A10_segA.push_res10 rcv = (if (rcv =? Z_OK) || (rcv =? Z_STREAM_END) then DSL_OK else DSL_LIBERR).
Proof.
  intros rcv. unfold A10_segA.push_res10. vm_compute DSL_OK. vm_compute DSL_LIBERR. unfold Z_OK, Z_STREAM_END.
  reflexivity.
Qed.

(** the switch table's shadow, from its shz (an 8-aligned 28-byte global: three zero granules, then the last) *)
Lemma sw_sh10 : forall m, shz psegs m A10_segA.A10_SWTAB 28 ->
  exists kr, u8ro psegs m (Z.shiftr A10_segA.A10_SWTAB 3 + SHB) [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 kr]
    /\ (kr = 0 \/ (1 <= kr <= 7 /\ 3 < kr)).
Proof.
  intros m (r & SL & U). unfold shz_bytes in U.
  replace (nshz A10_segA.A10_SWTAB 28) with 4%nat in U by (vm_compute; reflexivity).
  cbn [Nat.pred repeat app] in U. unfold shadow_of in U.
  exists r. split; [exact U|].
  unfold shz_last_ok in SL. destruct SL as [SL|SL]; [left; exact SL| right].
  unfold A10_segA.A10_SWTAB in *. cbn in SL |- *. Z.div_mod_to_equations. lia.
Qed.

(** a word is the word of its value mod 2^64 *)
Lemma wz_mod10 : forall x, Z_to_bv 64 x = Z_to_bv 64 (x mod 2^64).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Zmod_mod. reflexivity.
Qed.

(* ---- LOCAL COPIES, TO BE REPLACED BY       's ATopKitA's (Orig/DUA/Sp/A_ipushDA l.90-121, l.151-158) ---- *)
(** note_counters' line (DU/Sp/A_notecnt.nc_line, restated) *)
Definition cnt_lineA (z : zstrm) : list Z :=
  s"  tin=" ++ udecZ (zs_total_in z) ++ s" tout=" ++ udecZ (zs_total_out z) ++ s" adler=" ++ DslZlib.hex8 (zs_adler z)
  ++ s" dtype=" ++ sdecZ (zs_data_type z) ++ nl.
Lemma cnt_lineA_len : forall z, 1 <= zlength (cnt_lineA z) <= 239.
Proof.
  intros z. unfold cnt_lineA, zlength, nl, DslZlib.hex8. cbv delta [DslBytes.byte].
  pose proof (A_copyTA.udecZ_lengthCT (zs_total_in z)) as L1. pose proof (A_copyTA.udecZ_lengthCT (zs_total_out z)) as L2.
  pose proof (ATopKitA.hexw_lengthIA 8 (zs_adler z) ltac:(lia)) as L3. pose proof (A_copyTA.sdecZ_lengthCT (zs_data_type z)) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (zs_total_in z)). generalize dependent (udecZ (zs_total_out z)).
  generalize dependent (DslZlib.hexw 8 (zs_adler z)). generalize dependent (sdecZ (zs_data_type z)). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma cnt_lineA_bytes : forall z, Forall (fun ch => 0 <= ch < 256) (cnt_lineA z).
Proof.
  intros. unfold cnt_lineA, nl, DslZlib.hex8.
  repeat first [apply ATopKitA.bytes_ok_hexwIA| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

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

(** the D-state and V after notes: what they keep *)
Lemma vnote_dA_keep20 : forall l (d : DS), let d' := A_nsiteS.vnote_dA true l d in
  d_h d' = d_h d /\ d_t d' = d_t d /\ d_prog d' = d_prog d /\ d_pc d' = d_pc d /\ d_fe d' = d_fe d
  /\ d_out_bytes d' = d_out_bytes d + zlength l.
Proof.
  intros l d. unfold A_nsiteS.vnote_dA. cbv zeta.
  destruct (d_terse d); [repeat split; reflexivity|]. destruct (262144 <? _); repeat split; reflexivity.
Qed.

Section P10D.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites *)
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis RSITE : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis MSITE : A_notemsgS.note_msg_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KCUR : A_kcurDS.keep_cur_defA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** the z_errmsg texts a deflate stream's msg can point at (A4A's ZERRA) *)
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).
  (** the result's switch table (a10A_s12; its last granule is partial) *)
  Hypothesis GS_SW10 : forall m, glob_shzA m -> shz psegs m A10_segA.A10_SWTAB 28.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.

  (** a live heap block's bytes and cells survive a note (A_ipushDA's note_heapk20 / heap_cells_keep20) *)
  Lemma note_heapk10 : forall F LA LBL RNG st m m' sp (b : ablk3) A bs,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= A -> A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b ->
    bytes_at psegs m A bs -> bytes_at psegs m' A bs.
  Proof. exact (A_noteKeepA.note_keeps_heap_bytesA AI FHB). Qed.
  Lemma heap_cells_keep10 : forall F LA LBL RNG st m m' sp (b : ablk3) A cs,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= A -> A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
    rw_cells psegs m A cs -> rw_cells psegs m' A cs.
  Proof.
    intros F LA LBL RNG st m m' sp b A cs AOK SPS HP Hb MU H1 H2 RC.
    apply (ShadowKitA.rw_cells_munch psegs _ m m' A cs RC MU). intros x Hx.
    exact (proj2 (A_noteKeepA.note_outside_heapA AI FHB F LA LBL RNG st m sp b x AOK SPS HP Hb ltac:(lia))).
  Qed.

  (** target_run's frame below the out slot, from the whole frame *)
  Lemma aframe_loA : forall (m : mem) sp FB T X hv sn st h2 fsv,
    rw_cells psegs m sp (aframe_cells FB T X hv sn st h2 fsv) -> rw_cells psegs m sp (aflo_cells FB T X).
  Proof.
    intros m sp FB T X hv sn st h2 fsv H. unfold aframe_cells in H. apply Startup_kit.rw_cells_app in H. exact (proj1 H).
  Qed.

  (*                   tail cut: the proof state of p10o_tailA after its line "pose proof (mfa_out_bytes _ _ _ MFT) as ",
     printed by a Show       (                /             ); image numerals as AddrA names / addr! (AddrA.<symbol> + offset) *)
  Lemma p10o_tailA_rest : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 : mem) (d00 d0 d4 : DS) (LA2 LBL : list ablk3) (ps : list Z) (K KT : Z) (s : PStateA) (m : mem) (c : vmc) (errv : word) (slot : N) (hn : Z) (ds' : deflate_state) (zr : ZRet) (pv : Z) (inb : list Z) (b0 b1 bb DI DO : Z) (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A3 A4 : Z) (T : atrsA) (XS : ascrA) (sn stw h2 : word) (fsv : list cell) (s0 y1 t0 t1 t2 w10 w11 w12 w13 w14 w15 w17 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) (junk : list byte) , let sp : Z := ac_sp F - 704 in let cap : Z := (b0 + 256 * b1) mod 16385 in let fl : Z := bb mod 7 in let X4 : ascrA := {| ax_112 := ax_112 XS; ax_120 := ax_120 XS; ax_128 := ax_128 XS; ax_136 := pv ≫ 3 + SHB; ax_144 := pv + 24; ax_152 := zlength inb; ax_160 := pv + 8; ax_168 := (pv + 32) ≫ 3 + SHB; ax_176 := (pv + 8) ≫ 3 + SHB; ax_248 := pv + 32; ax_424 := ax_424 XS |} in forall (AOK : actx_okA F) (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE) (FP : fpA F RNG0) (FPLE : AFpZone.fpk (ac_L F) RNG0 RNG) (FSV : cells_size fsv = 104%nat) (AX : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s m c [] errv) (PR00 : presFA AI F (winVA F) m00 m0) (AFK0 : afkA F m0) (MFT : mfA KT d00 d4) (KT0 : 0 <= KT <= 16) (ROOM : arm_room d00) (PROG0 : 0 < zlength (d_prog d00)) (RSV : AMalloc_iface.aresv_ok (ac_L F) RESV) (SLT : (slot < 16)%N) , let z : zstrm := zr_strm zr in forall (NTH : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := Z.lor hn 256 |}) (PWSL : nthN slot ps 0 = pv) (HNR : 0 <= hn < 2 ^ 64) (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)]) (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31) , let out : list Z := zr_output zr in forall (CUR : ZdDeflRepA.zs_cursorsA m pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr) (DO + zlength out) (cap - zlength out)) (OUT : rw_cells psegs m DO [CB (length out) (to_bytes out); CB (Z.to_nat (cap - zlength out)) junk]) (ZCR : 0 <= zr_consumed zr <= zlength inb) (ZOR : zlength out <= cap) (OUTB : Forall (λ b : Z, 0 <= b < 256) out) (INL : zlength inb <= 8192) (B0R : 0 <= b0 < 256) (B1R : 0 <= b1 < 256) (BBR : 0 <= bb < 256) (FC : frm0 fc) (AOK2 : actx_siteA F) (MO : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m c ([] ++ LA2) LBL errv) (FRM : rw_cells psegs m sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) (FSZ : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) = ac_sp F) (SPL4 : ac_lo F + 4096 <= sp) (PR0m : presFA AI F (winVA F) m0 m) (DI0 : dinv d4) (PWS : pws c = ps) (FP2 : fpA F RNG) (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m) (HA : Z → option Z) (LX : LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d4 (pws c) LA2 LBL HA) (MI : mem_inv psegs m) (A32 : ac_sp F mod 32 = 0) (ALO : ATOP + 4096 <= ac_lo F) (ALS : ac_lo F + ARM_STACK_A <= ac_sp F) (AAB : ac_sp F <= ac_ab F) (AB47 : ac_ab F <= 2 ^ 47) (FR32 : ac_fr F mod 32 = 0) (INBF : In (ac_buf F) (ac_lb F)) (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)) (FKR : HIDE10t (ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ))) (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) (VFK : ∃ c : Z, In {| ABase.ab_kind := ABase.ABFake c; ABase.ab_addr := ac_fr F; ABase.ab_size := AFake_iface.fk_fsize c |} (ac_fk F) ∧ A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize c) (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3) (UZ2 : In [ABase.AMALLOC_PC; (addr! AddrA.f_dsl_zalloc) + 104] (ABase.al_U (ac_L F))) (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))) (RV : HIDE10t (amem_rng (V_A F) A_V_SIZE)) (VIM : AddrA.img_hi <= V_A F) (VAB : V_A F + A_V_SIZE <= ac_ab F) (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0) (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3) (ATR : atraces_okA (ac_L F)) (AL : 140735332483072 <= ATOP) (AH : ATOP <= 140737479966720) (FSTK2 : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)) (FIMG2 : ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)) (SLOTS : ∀ i : nat, (i < 16)%nat → LibRepA.slot_repA ZdRepA.srep_defA ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d4) LBL) HA LA2 (nth i ps 0) (nth i (d_h d4) h_empty)) (LEN4 : (4 ≤ length LA2)%nat) (SLT' : (N.to_nat slot < 16)%nat) (NTHi : nth (N.to_nat slot) (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := Z.lor hn 256 |}) (PWSi : nth (N.to_nat slot) ps 0 = pv) (HPV : LibRepA.hpA (Some (ZO_def z ds')) pv) (psb : aptrA) (Asb ksb : Z) (Hsblk : In (psb, Asb, ksb) (A_hsiteS.pay_arenaA LA2)) (Epv : pv = Asb + 16) (Hssz : 16 + 112 <= ksb) (SRI : ZdRepA.srep_defA m (LibRepA.bmapA (d_blocks d4) LBL) HA pv z ds') (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL)) (ABR : ABase.ablock_range Asb ksb) (BKs : HIDE10t (AddrA.img_hi <= Asb ∧ Asb + ksb <= 2147446784 ∨ 17594333495296 <= Asb ∧ Asb + ksb <= ATOP)) (K0s : 0 <= ksb) (BTs : Asb + ksb <= ATOP) (A16s : Asb mod 16 = 0) (BKs0 : AddrA.img_hi <= Asb) (ZB : ASegKitA.zsblkS sp pv) (PV8 : pv mod 8 = 0) (PVB1 : Asb <= pv) (PVB2 : pv + 112 <= Asb + ksb) (PV0 : 0 <= pv) (PV60 : pv + 112 <= 2 ^ 60) (SZP : shz psegs m pv 112) (AWP : Callee6a.asan_win m pv 112) (RPV : ExecF.rng RNG pv 112) (WPV : CalleeF6a.win_shad_rng RNG pv 112) (SZ0P : shz0 psegs m pv 112) (SHP : ∀ k : Z, 0 <= k < 14 → u8ro psegs m ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]) (RSH : ExecF.rng RNG (pv ≫ 3 + SHB) 14) (FLO : rw_cells psegs m sp (aflo_cells (ac_fr F) T X4)) (C136 : rw_cells psegs m (sp + 136) [C8 (wz (pv ≫ 3 + SHB)); C8 (wz (pv + 24)); C8 (wz (zlength inb)); C8 (wz (pv + 8)); C8 (wz ((pv + 32) ≫ 3 + SHB)); C8 (wz ((pv + 8) ≫ 3 + SHB))]) (C248 : rw_cells psegs m (sp + 248) [C8 (wz (pv + 32))]) (C424 : rw_cells psegs m (sp + 424) [C8 (wz (ax_424 XS))]) (CNI : rw_cells psegs m (pv + 0) [C8 (wz (DI + zr_consumed zr))]) (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb - zr_consumed zr))]) (CNO : rw_cells psegs m (pv + 24) [C8 (wz (DO + zlength out))]) (CAO : rw_cells psegs m (pv + 32) [C4 (wz (cap - zlength out))]) (SPR : 2 ^ 32 <= sp ∧ sp + 704 <= 2 ^ 47) (SP0 : 0 <= sp) (ES : sp = ac_s1 F) (CAPR : 0 <= cap < 16385) (FLR : 0 <= fl < 7) (m5 : mem) (MU5 : munch [(sp + 424, sp + 432)] m m5) (WM5 : wmono psegs m m5) (MI5 : mem_inv psegs m5) (N424 : rw_cells psegs m5 (sp + 424) [C8 (wz (Z.of_N 10))]) , let X5 : ascrA := AFrameWA.ascr_set424 X4 (Z.of_N 10) in forall (AF5 : aframeA F T X5 (wz hn) sn stw h2 fsv m5) (FRM5 : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)) (AX5 : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) K d4 s m5 c [] errv) (MO5 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d4 s m5 c ([] ++ LA2) LBL errv) (FRM5' : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)) (FSZ5 : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)) = ac_sp F) (PR05 : presFA AI F (winVA F) m0 m5) , let wb : Z := WB_OF hn in forall (WBR : - 2 ^ 31 <= wb < 2 ^ 31) , let line1 : list Z := dpush_lineA wb fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr) in forall (RM1 : d_pc d00 <= d_fe d00) (RM2 : d_alloc_n d00 + ARM_TICKS_MAX < 2 ^ 31) (RM3 : d_out_bytes d00 + ARM_OUT_MAX < 2 ^ 62) (OB4 : d_out_bytes d4 + 239 < 2 ^ 63) (u5 : ()) (sN1 : PStateA) (RNG5 : footprint) (FPLE5 : AFpZone.fpk (ac_L F) RNG RNG5) (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 : word) (FR5 : bvmap 5 word) (fc5 : bv 32) (m6 : mem) (FC5 : frm0 fc5) (MO6 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG5 (u5, A_nsiteS.vnote_dA true line1 d4).2 sN1 m6 (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) LA2 LBL errv) (PR56 : presFA AI F (winVA F) m5 m6) (MU56 : munch (A_nsiteS.noteWA F sp) m5 m6) (WM56 : wmono psegs m5 m6) (KP56 : ∀ a : Z, sp <= a < 2 ^ 64 → m6 (wa a) = m5 (wa a)) (SCR6 : scratch_okA m6 (u5, A_nsiteS.vnote_dA true line1 d4).2 LA2) (HP6 : AHEAPa (ac_L F) RNG5 (psa_m sN1) (LBa F LA2 LBL) m6) (HP5 : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL) m5) (FP5 : fpA F RNG5) (FSTK5 : ExecF.rng RNG5 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)) (FIMG5 : ExecF.rng RNG5 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)) (LA0' : list ablk3) (q1 q2 q3 q4 : aptrA) (B1 B3s B4s : Z) (k1 k2 k3 : list byte) (COUT6 : rw_cells psegs m6 (addr! AddrA.d_sc_out) [C8 (wz DO)]) (ELA' : LA2 = LA0' ++ [(q4, B4s, 32784); (q3, B3s, 32784); (q2, DO - 16, 16400); (q1, B1, 8208)]) (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)) (BKo : HIDE10t (AddrA.img_hi <= DO - 16 ∧ DO - 16 + 16400 <= 2147446784 ∨ 17594333495296 <= DO - 16 ∧ DO - 16 + 16400 <= ATOP)) (BTo : DO - 16 + 16400 <= ATOP) (DOR : AddrA.img_hi + 16 <= DO ∧ DO + 16384 <= ATOP) (BYm : bytes_at psegs m DO (to_bytes out)) (LOUT : Z.of_nat (length (to_bytes out)) = zlength out) (BY5 : bytes_at psegs m5 DO (to_bytes out)) (BY6 : bytes_at psegs m6 DO (to_bytes out)) (RDO : ExecF.rng RNG5 DO 16384) (WDO : ExecF.rng RNG5 (64 * (DO / 64) / 8 + SHB) (64 * ((DO + 16384 + 63) / 64) / 8 + SHB - (64 * (DO / 64) / 8 + SHB))) (SHD : ∀ x : Z, AsanEmbed.shad x = x / 8 + SHB) (OL0 : 0 <= zlength out) (FRM6f : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)) (OB6 : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + 239 < 2 ^ 63) (u6 : ()) (sN2 : PStateA) (RNG6 : footprint) (FPLE6 : AFpZone.fpk (ac_L F) RNG5 RNG6) (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 : word) (FR6 : bvmap 5 word) (fc6 : bv 32) (m7 : mem) (FC6 : frm0 fc6) , let rline : list DslBytes.byte := report_line (DslBytes.s "def_push") (zr_rc zr) out in forall (MO7 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG6 (u6, A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)).2 sN2 m7 (U_vnote.vnote_vmc 1 (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) rline (U_vnote.vnote_emitted (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) LA2 LBL errv) (PR67 : presFA AI F (winVA F) m6 m7) (MU67 : munch (A_nsiteS.noteWA F sp) m6 m7) (WM67 : wmono psegs m6 m7) (KP67 : ∀ a : Z, sp <= a < 2 ^ 64 → m7 (wa a) = m6 (wa a)) (HP7 : AHEAPa (ac_L F) RNG6 (psa_m sN2) (LBa F LA2 LBL) m7) (MI7 : mem_inv psegs m7) (FPLE5_6 : AFpZone.fpk (ac_L F) RNG RNG6) (FP6 : fpA F RNG6) (FSTK6 : ExecF.rng RNG6 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)) (FIMG6 : ExecF.rng RNG6 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)) (KEEP3 : ∀ (A : Z) (cs : list cell), Asb <= A → A + Z.of_nat (cells_size cs) <= Asb + ksb → rw_cells psegs m A cs → rw_cells psegs m7 A cs) (ds2 : deflate_state) (SS : Z) (pp0 : DSLayout.ds_ptrs) (gh0 : Z) (ZcTI : rw_cells psegs m (pv + 16) [C8 (wz (zs_total_in z))]) (ZcTO : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]) (ZcDT : rw_cells psegs m (pv + 88) [C4 (wz (zs_data_type z))]) (ZcAD : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]) (ma : Z) (ZMg : ZdRepA.zmsg_defA (zs_msg z) ma) (ZcMSc : rw_cells psegs m (pv + 48) [C8 (wz ma)]) (ZcRI : 0 <= zs_total_in z < 2 ^ 64) (ZcRO : 0 <= zs_total_out z < 2 ^ 64) (ZcRA : 0 <= zs_adler z < 2 ^ 64) (ZcRD : - 2 ^ 31 <= zs_data_type z < 2 ^ 31) (TI7 : rw_cells psegs m7 (pv + 16) [C8 (wz (zs_total_in z))]) (TO7 : rw_cells psegs m7 (pv + 40) [C8 (wz (zs_total_out z))]) (DT7 : rw_cells psegs m7 (pv + 88) [C4 (wz (zs_data_type z))]) (AD7 : rw_cells psegs m7 (pv + 96) [C8 (wz (zs_adler z))]) (SZP7 : shz psegs m7 pv 112) (RPV7 : ExecF.rng RNG6 pv 112) (WPV7 : CalleeF6a.win_shad_rng RNG6 pv 112) (SZ0P7 : shz0 psegs m7 pv 112) (SHP7 : ∀ k : Z, 0 <= k < 14 → u8ro psegs m7 ((pv + 8 * k) ≫ 3 + SHB) [Z_to_bv 8 0]) (RSH7 : ExecF.rng RNG6 (pv ≫ 3 + SHB) 14) (FRM7f : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)) (OB7 : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + 239 < 2 ^ 63) (u7 : ()) (sN3 : PStateA) (RNG7 : footprint) (FPLE7 : AFpZone.fpk (ac_L F) RNG6 RNG7) (q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : word) (FR7 : bvmap 5 word) (fc7 : bv 32) (m8 : mem) (FC7 : frm0 fc7) , let cline : list Z := cnt_lineA z in forall (MO8 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG7 (u7, A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))).2 sN3 m8 (U_vnote.vnote_vmc 1 (U_vnote.vnote_vmc 1 (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) rline (U_vnote.vnote_emitted (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) cline (U_vnote.vnote_emitted (U_vnote.vnote_vmc 1 (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) rline (U_vnote.vnote_emitted (U_vnote.vnote_vmc 1 c line1 (U_vnote.vnote_emitted c (zlength line1))) (zlength rline))) (zlength cline))) LA2 LBL errv) (PR78 : presFA AI F (winVA F) m7 m8) (MU78 : munch (A_nsiteS.noteWA F sp) m7 m8) (WM78 : wmono psegs m7 m8) (KP78 : ∀ a : Z, sp <= a < 2 ^ 64 → m8 (wa a) = m7 (wa a)) (HP8 : AHEAPa (ac_L F) RNG7 (psa_m sN3) (LBa F LA2 LBL) m8) (MI8 : mem_inv psegs m8) (GLOB8 : glob_shzA m8) (FPLE5_7 : AFpZone.fpk (ac_L F) RNG RNG7) (FP7 : fpA F RNG7) (FSTK7 : ExecF.rng RNG7 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)) (FIMG7 : ExecF.rng RNG7 AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)) (MC8 : rw_cells psegs m8 (pv + 48) [C8 (wz (ma mod 2 ^ 64))]) (SZP8 : shz psegs m8 pv 112) (RPV8 : ExecF.rng RNG7 pv 112) (WPV8 : CalleeF6a.win_shad_rng RNG7 pv 112) (SZ0P8 : shz0 psegs m8 pv 112) (MSH8 : u8ro psegs m8 (shadow_of (pv + 48)) [Z_to_bv 8 0]) (RMS8 : ExecF.rng RNG7 (shadow_of (pv + 48)) 1) (MSGN : zs_msg z = MSG_NULL → ma mod 2 ^ 64 = 0) (MSGT : zs_msg z ≠ MSG_NULL → 0 < ma mod 2 ^ 64 ∧ A_notemsgS.msg_strA m8 (ma mod 2 ^ 64) (ZApiMisc.zmsg (zs_msg z))) (OB8 : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) + 239 < 2 ^ 63) , implMDA RNG7 ((ZArmsGen.note_msg psa_so set_so_psa z;;; keepD (amallocD RESV) afreeD K_ZBUF out;;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))) sN3 (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 10 d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A) s0) (MS (mkR (wz A10_segA2.A10_RET_NOTE2) (wz sp) (wz (ac_gp F)) (wz RATP_A) q0 q1' q2' s0 (wz sp) q3' q4' q5 q6 q7 q8 q9 q10 (wz fl) (wz pv) (wz (zlength out)) (wz ((pv + 24) ≫ 3 + SHB)) (wz (zr_rc zr)) (wz (shadow_of (ac_fr F))) (wz cap) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) q11 q12 q13 q14) FR7 (ret_pc (wz A10_segA2.A10_RET_NOTE2)) fc7 None m8 (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ds' zr pv inb b0 b1 bb DI DO LA0 p1 p2 p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 w10 w11 w12 w13 w14 w15 w17 t3 t4 t5 t6 FR fc junk sp cap fl X4 AOK ESP FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT z NTH PWSL HNR ELA RCR out CUR OUT ZCR ZOR OUTB INL B0R B1R BBR FC AOK2 MO FRM FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR AL AH FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR BKs K0s BTs A16s BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH FLO C136 C248 C424 CNI CAI CNO CAO SPR SP0 ES CAPR FLR m5 MU5 WM5 MI5 N424 X5 AF5 FRM5 AX5 MO5 FRM5' FSZ5 PR05 wb WBR line1 RM1 RM2 RM3 OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5 MO6 PR56 MU56 WM56 KP56 SCR6 HP6 HP5 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BKo BTo DOR BYm LOUT BY5 BY6 RDO WDO SHD OL0 FRM6f OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6 rline MO7 PR67 MU67 WM67 KP67 HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 ds2 SS pp0 gh0 ZcTI ZcTO ZcDT ZcAD ma ZMg ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7 DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f OB7 u7 sN3 RNG7 FPLE7 q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 cline MO8 PR78 MU78 WM78 KP78 HP8 MI8 GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8 RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT OB8.
    (* ==== a10o_s10: note_msg(V, s) (the opened site) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s10 FR7 fc7 sp (V_A F) _ RNG7 m8 pv).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (MSITE F RNG7 _ sN3 m8 _ LA2 LBL errv z pv (ma mod 2^64) sp).
      - exact AOK2.
      - exact FP7.
      - exact MO8.
      - exact SMF0.
      - exact SMF3.
      - change (ac_sp F) with (ac_sp F). subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - change (ac_sp F) with (ac_sp F). subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - exact MC8.
      - clear - PV8. Z.div_mod_to_equations. lia.
      - lia.
      - left. clear - PVB2 BTs ALO. lia.
      - lia.
      - exact MSH8.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV8| lia| lia].
      - exact RMS8.
      - exact MSGN.
      - exact MSGT.
      - exact OB8.
      - exact FC7. }
    cbv beta. intros [u8 d8] sN4 RNG8 ms8 (FPLE8 & PO8).
    destruct PO8 as (e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & e8 & e9 & e10 & e11 & e12 & e13 & e14 & FR8 & fc8 & m9 & ->
                     & FC8 & ED8 & MO9 & PR89 & MU89 & WM89 & KP89).
    cbn [snd] in ED8. subst d8. cbn [fst snd].
    pose proof MO9 as (_ & _ & _ & _ & SCR9 & HP9 & _). fold (LBa F LA2 LBL) in HP9.
    assert (FP8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG8) by (fpAk FPLE8; exact FP7).
    pose proof FP8 as (_ & _ & FIMG8 & _).
    set (mline := A_notemsgS.nm_lineA z) in *.
    set (d9 := A_nsiteS.vnote_dA true mline (A_nsiteS.vnote_dA true cline
                 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))) in *.
    (* ---- sc_out's cell at m9 ---- *)
    pose proof SCR9 as (_ & _ & _ & _ & LA0'' & r1' & r2' & r3' & r4' & E1 & E2 & E3 & E4 & i1 & i2 & i3 & ELA''
                        & CIN9 & COUT9 & _).
    assert (EE2 : E2 = DO - 16).
    { rewrite ELA in ELA''. apply (f_equal (@rev ablk3)) in ELA''. rewrite !rev_app_distr in ELA''. cbn [rev app] in ELA''.
      injection ELA''. intros. lia. }
    subst E2. replace (DO - 16 + 16) with DO in COUT9 by lia.
    (* ---- the arm's frame at m9 (every call kept the bytes at or above sp) ---- *)
    assert (FRM9 : rw_cells psegs m9 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
    { apply (keep_cells20 m8 m9 sp sp _ SP0 (Z.le_refl _) KP89).
      apply (keep_cells20 m7 m8 sp sp _ SP0 (Z.le_refl _) KP78).
      exact FRM7f. }
    pose proof FP8 as (FSTK8 & _).
    (* ---- the produced bytes at m9 (three more notes, each keeping a live heap block) ---- *)
    assert (BY9 : bytes_at psegs m9 DO (to_bytes out)).
    { assert (SPS : sp <= ac_sp F) by (change (ac_sp F) with (ac_sp F); subst sp; lia).
      assert (B1' : ab3_addr (p2, DO - 16, 16400) <= DO) by (unfold ab3_addr; cbn; lia).
      assert (B2' : DO + Z.of_nat (length (to_bytes out)) <= ab3_addr (p2, DO - 16, 16400) + ab3_size (p2, DO - 16, 16400))
        by (unfold ab3_addr, ab3_size; cbn; rewrite LOUT; clear - ZOR CAPR; zl10t; lia).
      apply (note_heapk10 F LA2 LBL RNG7 _ m8 m9 sp _ DO _ AOK2 SPS HP8 HoL MU89 B1' B2').
      apply (note_heapk10 F LA2 LBL RNG6 _ m7 m8 sp _ DO _ AOK2 SPS HP7 HoL MU78 B1' B2').
      apply (note_heapk10 F LA2 LBL RNG5 _ m6 m7 sp _ DO _ AOK2 SPS HP6 HoL MU67 B1' B2').
      exact BY6. }
    (* ---- the D-state at keep: dinv, the program, the slot ---- *)
    pose proof (vnote_dA_keep20 line1 d4) as (K1h & K1t & K1p & K1c & K1f & K1o).
    pose proof (vnote_dA_keep20 rline (A_nsiteS.vnote_dA true line1 d4)) as (K2h & K2t & K2p & K2c & K2f & K2o).
    pose proof (vnote_dA_keep20 cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
      as (K3h & K3t & K3p & K3c & K3f & K3o).
    pose proof (vnote_dA_keep20 mline (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline
                                                   (A_nsiteS.vnote_dA true line1 d4)))) as (K4h & K4t & K4p & K4c & K4f & K4o).
    fold d9 in K4h, K4t, K4p, K4c, K4f, K4o.
    assert (LL1 : zlength line1 <= 239) by exact (proj2 (dpush_line_lenA _ _ _ _ _ _)).
    (* report_line is a list byte; the notes' lines are list Z (DslBytes.byte = Z): state it at Z, as EOB reads it *)
    assert (LLR : @zlength Z rline <= 239)
      by exact (proj2 (ATopKitA.report_line_lenA (DslBytes.s "def_push"%string) (zr_rc zr) out ltac:(cbn; lia))).
    assert (LLC : zlength cline <= 239) by exact (proj2 (cnt_lineA_len z)).
    assert (LLM : zlength mline <= 239).
    { unfold mline, A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL); [vm_compute; discriminate|].
      exact (proj2 (ATopKitA.report_line_lenA (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z)) ltac:(cbn; lia))). }
    assert (EOB : forall l (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l).
    { intros l d. unfold A_nsiteS.vnote_dA. destruct (d_terse d); [reflexivity|]. destruct (262144 <? _); reflexivity. }
    pose proof (mfa_out_bytes _ _ _ MFT) as OBX.
    assert (DI9 : dinv d9).
    { unfold d9. apply (ArmKit25A.vnote_d_dinv true mline _ LLM);
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1 LLR LLC; lia)|].
      apply (ArmKit25A.vnote_d_dinv true cline _ LLC);
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1 LLR; lia)|].
      apply (ArmKit25A.vnote_d_dinv true rline _ LLR);
        [(rewrite !EOB; unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0 LL1; lia)|].
      apply (ArmKit25A.vnote_d_dinv true line1 _ LL1);
        [(unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; clear - OBX RM3 KT0; lia)| exact DI0]. }
    assert (PROG9 : 0 < zlength (d_prog d9)).
    { rewrite K4p, K3p, K2p, K1p, (mfa_prog _ _ _ MFT). exact PROG0. }
    assert (PC4 : d_pc d4 <= d_fe d4)
      by (pose proof (mfa_pc _ _ _ MFT) as X1; pose proof (mfa_fe _ _ _ MFT) as X2; clear - X1 X2; lia).
    assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite K4c, K3c, K2c, K1c, K4f, K3f, K2f, K1f; exact PC4).
    assert (NTH9 : nthN slot (d_h d9) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := Z.lor hn 256 |})
      by (rewrite K4h, K3h, K2h, K1h; exact NTH).
    (* ==== a10o_s11: keep(V, K_ZBUF, sc_out, produced), then the cursor clears (KCUR_DEF, A_kcurDS) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s11 FR8 fc8 sp (V_A F) _ RNG8 m9 AddrA.p_target_run__51c DO (wz (zlength out)));
      [ clear - DOR AH; lia | clear - SPR; lia | clear - SPR; lia | clear; lia | clear; lia
      | exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 (aframe_loA _ _ _ _ _ _ _ _ _ _ FRM9)))
      | exact (proj1 COUT9)
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK8| |]; subst sp; unfold ARM_STACK_A in *;
          clear - ALS TOP; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMG8| |]; clear; lia | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (KCUR F RNG8 d9 sN4 m9 _ LA2 LBL errv K_ZBUF out DO (p2, DO - 16, 16400) sp
                (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) slot z ds' (Z.lor hn 256) pv).
      - exact AOK2.
      - exact FP8.
      - exact MO9.
      - exact DI9.
      - exact PROG9.
      - exact PC9.
      - exact RSV.
      - exact FRM9.
      - exact FSZ5.
      - subst sp. lia.   (* r3: the contract set r4 (board                  ): sp <= ac_sp F - 32 *)
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - change (ac_sp F) with (ac_sp F). subst sp. unfold ARM_STACK_A, KILL_STACK_A. clear - ALS. lia.
      - right. reflexivity.
      - exact OUTB.
      - (clear - ZOR CAPR OL0; zl10t; lia).
      - exact BY9.
      - exact HoL.
      - unfold ab3_addr. cbn. lia.
      - (unfold ab3_addr, ab3_size; cbn; clear - ZOR CAPR OL0; zl10t; lia).
      - vm_compute. reflexivity.
      - exact FC8.
      - exact SLT.
      - exact NTH9.
      - (unfold pws; cbn; rewrite <- PWS in PWSL; exact PWSL). }
    cbv beta. intros [u10 d10] sK RNG10 ms10 (FPLE10 & KPO).
    destruct KPO as (ra & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR10 & fc10
                     & m10 & c10 & -> & FC10 & MC10 & FRM10 & PR910 & DI10 & MF10 & WV10 & CURW & SHC & (RPV10 & RSH10)
                     & CLR).
    cbn [snd] in *.
    apply A_zallocA.implMDA_retD.
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA _ RNG10 _ sK m10 _) MC10) as (LA10 & LBL10 & errv10 & MO10).
    pose proof MO10 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI10 & _ & _ & _ & _ & _ & _ & GS10
                        & _).
    destruct CURW as (ni' & ai' & no' & ao' & CNI' & CAI' & CNO' & CAO').
    assert (C0' : rw_cells psegs m10 pv [C8 ni'; C4 ai']).
    { apply (proj2 (Startup_kit.rw_cells_app psegs m10 pv [C8 ni'] [C4 ai'])).
      split; [rewrite Z.add_0_r in CNI'; exact CNI'|]. exact CAI'. }
    assert (C24'' : rw_cells psegs m10 (pv + 24) [C8 no'; C4 ao']).
    { apply (proj2 (Startup_kit.rw_cells_app psegs m10 (pv + 24) [C8 no'] [C4 ao'])).
      split; [exact CNO'|]. replace (pv + 24 + Z.of_nat (cells_size [C8 no'])) with (pv + 32) by (cbn; lia). exact CAO'. }
    (* ---- the frame's words the last piece reads, at m10 ---- *)
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ _ FRM10) as FLO10.
    assert (FP6' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG6 RNG10).
    { fptr; [exact FPLE7|].
      fptr; [exact FPLE8| exact FPLE10]. }
    assert (FP10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG10) by (fpAk FPLE10; exact FP8).
    pose proof FP10 as (FSTK10 & _ & FIMG10 & FIMGS10 & _).
    destruct (sw_sh10 m10 (GS_SW10 m10 GS10)) as (kr & SHT & KR).
    (* ==== a10o_s12: the four cursors cleared ; s5 := the op index back ; s6 = the result (the table) ; the clamp ==== *)
    eapply (A10_segA.a10o_s12 FR10 fc10 sp (V_A F) _ RNG10 m10 pv (zlength inb) (zr_rc zr) kr (wz (Z.of_N 10%N)) ni' ai' no' ao').
    { exact ZB. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { exact RCR. }
    { exact MI10. }
    { exact (A_tr_closeA.rw_cells_takeA _ _ _ 6 (A_tr_closeA.rw_cells_skipA _ _ _ 17 FLO10)). }
    { exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO10)). }
    { exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FLO10)). }
    { exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 57 FLO10)). }
    { exact C0'. }
    { exact C24''. }
    { pose proof (SHC 0 ltac:(lia)) as X0. rewrite Z.mul_0_r, Z.add_0_r in X0. exact X0. }
    { exact (SHC 1 ltac:(lia)). }
    { exact (SHC 3 ltac:(lia)). }
    { exact (SHC 4 ltac:(lia)). }
    { exact SHT. }
    { exact KR. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV10| lia| lia]. }
    { exact RSH10. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK10| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMGS10| |];
        unfold shadow_of, A10_segA.A10_SWTAB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear; Z.div_mod_to_equations; lia. }
    { exact FIMG10. }
    intros m11 MU11 WM11 MI11 Z0 Z24 z10 z11 z12.
    (* ---- the clears closed (the keep site's continuation) ---- *)
    assert (CW11 : LibRepA.zs_curwA m11 pv (wz 0) (wz 0) (wz 0) (wz 0)).
    { destruct (proj1 (Startup_kit.rw_cells_app psegs m11 pv [C8 (wz 0)] [C4 (wz 0)]) Z0) as [Z0a Z0b].
      destruct (proj1 (Startup_kit.rw_cells_app psegs m11 (pv + 24) [C8 (wz 0)] [C4 (wz 0)]) Z24) as [Z24a Z24b].
      unfold LibRepA.zs_curwA. cbn [cells_size csize Z.of_nat] in Z0b, Z24b.
      split; [rewrite Z.add_0_r; exact Z0a|]. split; [exact Z0b|]. split; [exact Z24a|].
      replace (pv + 32) with (pv + 24 + 8) by lia. exact Z24b. }
    destruct (CLR m11 MU11 WM11 MI11 CW11) as (MC11 & PR911).
    (* ---- the frame and the locals at m11 ; the preservation from the arm's entry ---- *)
    assert (FRM11 : rw_cells psegs m11 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv)).
    { apply (ShadowKitA.rw_cells_munch psegs _ m10 m11 sp _ FRM10 MU11). intros x [Hx _]. cbn [outside].
      unfold HIDE10t in BKs. subst sp. unfold ARM_STACK_A in *.
      clear - Hx BKs BTs Epv Hssz ALO ALS AL AH. repeat split; try exact I; lia. }
    assert (PR0_11 : presFA AI F (winVA F) m0 m11).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR05|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR56|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR67|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR78|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR89| exact PR911]. }
    assert (AK11 : afkA F m11) by exact (ASpKitS.afk_keepVA AI F m0 m11 AOK PR0_11 AFK0).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (PR00_11 : presFA AI F (winArmA F) m00 m11).
    { eapply (ASpPres.presFA_weaken AI F (winVA F)); [| exact WVA].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR00| exact PR0_11]. }
    (* ---- the model frame: KT + 4 notes ---- *)
    assert (MT : mfA (KT + 4) d00 d10).
    { assert (M1 : mfA 1 d4 (A_nsiteS.vnote_dA true line1 d4))
        by (apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true line1 d4 LL1 PC4)).
      assert (M2 : mfA 1 (A_nsiteS.vnote_dA true line1 d4) (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
        by (apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true rline _ LLR); rewrite K1c, K1f; exact PC4).
      assert (M3 : mfA 1 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))
                     (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))))
        by (apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true cline _ LLC); rewrite K2c, K2f, K1c, K1f; exact PC4).
      assert (M4 : mfA 1 (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4))) d9)
        by (unfold d9; apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true mline _ LLM);
            rewrite K3c, K3f, K2c, K2f, K1c, K1f; exact PC4).
      replace (KT + 4) with (KT + 1 + 1 + 1 + 1 + 0) by lia.
      eapply mfA_trans; [| exact MF10| lia| lia].
      eapply mfA_trans; [| exact M4| lia| lia].
      eapply mfA_trans; [| exact M3| lia| lia].
      eapply mfA_trans; [| exact M2| lia| lia].
      eapply mfA_trans; [exact MFT| exact M1| lia| lia]. }
    assert (FP2' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG10)
      by (fptr;
          [fptr; [exact FPLE5| exact FPLE6]| exact FP6']).
    (* ==== the end: the clamp entry (      's post) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    rewrite (push_res_eq10 (zr_rc zr)).
    subst sp. replace (ac_sp F - 704) with (ac_s1 F) in * by (clear - ESP; unfold A_TRF_SIZE in ESP; lia).
    change (wz A10_segA.A10_EXIT) with (wz A_tr_tailA.A_T_CLAMP).
    assert (RBX : 0 <= (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR) < 2 ^ 64)
      by (destruct ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool; [unfold DSL_OK| unfold DSL_LIBERR]; lia).
    refine (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG10 10%N
              (if ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END))%bool then DSL_OK else DSL_LIBERR)
              d00 d10 sK T X5 (wz hn) sn stw h2
              fsv m00 m11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
    eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA
              F RNG0 RNG10 d00 d10 sK m00 m11 c10 T X5 (wz hn) sn stw h2 fsv (KT + 4)).
    - fptr; [exact FPLE| exact FP2'].
    - exact FP10.
    - exact ESP.
    - exact AOK.
    - exact MC11.
    - exact FRM11.
    - exact AK11.
    - exact PR00_11.
    - exact DI10.
    - destruct MT; constructor; assumption.
    - clear - KT0. unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia.
    - exact FC10.
  Qed.

  (** THE TAIL, from A10_T to the clamp entry *)
  Lemma p10o_tailA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m0 : mem) (d00 d0 d4 : DS) LA2 LBL ps K KT
      s m c errv (slot : N) (hn : Z) (ds' : deflate_state) (zr : ZRet) (pv : Z) (inb : list Z) (b0 b1 bb DI DO : Z)
      (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A3 A4 : Z)
      (T : atrsA) (XS : ascrA) (sn stw h2 : word) (fsv : list cell) (s0 : word)
      (y1 t0 t1 t2 w10 w11 w12 w13 w14 w15 w17 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32) junk,
    let sp := ac_sp F - 704 in
    let cap := (b0 + 256 * b1) mod 16385 in
    let fl := bb mod 7 in
    let X4 := ASCRA (ax_112 XS) (ax_120 XS) (ax_128 XS) (Z.shiftr pv 3 + SHB) (pv + 24) (zlength inb) (pv + 8)
                    (Z.shiftr (pv + 32) 3 + SHB) (Z.shiftr (pv + 8) 3 + SHB) (pv + 32) (ax_424 XS) in
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG -> cells_size fsv = 104%nat ->
    AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) K d4 s m c [] errv ->
    presFA AI F (winVA F) m00 m0 -> afkA F m0 ->
    A_ksiteS.mfA KT d00 d4 -> 0 <= KT <= 16 -> arm_room d00 -> 0 < zlength (d_prog d00) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    (slot < 16)%N ->
    nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn 256 |} ->
    nthN slot ps 0 = pv -> 0 <= hn < 2^64 ->
    LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)] ->
    -2^31 <= zr_rc zr < 2^31 ->
    ZdDeflRepA.zs_cursorsA m pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
      (DO + zlength (zr_output zr)) (cap - zlength (zr_output zr)) ->
    rw_cells psegs m DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                         CB (Z.to_nat (cap - zlength (zr_output zr))) junk] ->
    0 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= cap ->
    Forall (fun b => 0 <= b < 256) (zr_output zr) ->
    zlength inb <= 8192 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc ->
    implMDA RNG (A10_modelA.p10A_tailM RESV hn (zlength inb) cap fl zr d4) s
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 10%N d00 m00 T sn stw fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR y1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz sp) w10 w11 w12 w13 w14 w15
               (wz hn) w17
               (wz fl) (wz pv) (wz (Z.of_N 10%N)) (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (zr_rc zr))
               (wz (shadow_of (ac_fr F))) (wz cap) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3 t4 t5 t6)
          FR (wz A10_segA.A10_T) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ds' zr pv inb b0 b1 bb DI DO LA0 p1 p2 p3 p4
           A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 w10 w11 w12 w13 w14 w15 w17 t3 t4 t5 t6 FR fc junk sp cap fl X4
           AOK ESP FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT NTH PWSL HNR ELA RCR CUR OUT ZCR ZOR OUTB INL
           B0R B1R BBR FC.
    pose proof (actx_okA_site F AOK) as AOK2.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0m & _ & _ & _ & _ & _ & DI0 & PWS & _ & _).
    assert (FP2 : fpA F RNG) by (fpAk FPLE; exact FP).
    pose proof MO as (_ & _ & _ & _ & _ & HP & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    fold (LBa F ([] ++ LA2) LBL) in HP. cbn [app] in HP, LR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    hide10t FKR. hide10t RV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP2 as (FSTK2 & _ & FIMG2 & _).
    change (ac_sp F) with (ac_sp F) in *. change (ac_lo F) with (ac_lo F) in *. change (V_A F) with (V_A F) in *.
    change (ac_L F) with (ac_L F) in *. change (ac_gp F) with (ac_gp F) in *.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & LEN4 & _).
    rewrite PWS in SLOTS.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHi : nth (N.to_nat slot) (d_h d4) h_empty
                   = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hn 256 |})
      by (rewrite <- nthN_nth; exact NTH).
    assert (PWSi : nth (N.to_nat slot) ps 0 = pv) by (rewrite <- nthN_nth; exact PWSL).
    pose proof (SLOTS (N.to_nat slot) SLT') as SR. rewrite NTHi, PWSi in SR.
    unfold LibRepA.slot_repA in SR. cbn [h_p h_kind h_n] in SR.
    destruct SR as (_ & HPV & ([[psb Asb] ksb] & Hsblk & Epv & Hssz) & SRI).
    unfold ab3_addr, ab3_size in Epv, Hssz. cbn [fst snd] in Epv, Hssz.
    (* ---- the z_stream: its block, its shadow ---- *)
    assert (HsL : In (psb, Asb, ksb) (ac_lb F ++ LA2 ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hsblk).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ psb Asb ksb HP
                  (In_LBa_l _ _ _ _ HsL)) as (_ & ABR & _ & _ & _ & _).
    pose proof ABR as (BKs & K0s & BTs & A16s).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKs.
    assert (BKs0 : AddrA.img_hi <= Asb) by (clear - BKs; lia).
    assert (ZB : ASegKitA.zsblkS sp pv).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      subst sp. unfold ARM_STACK_A in *. clear - BKs Epv Hssz BTs AL AH ALO ALS AAB AB47. unfold HIDE10t in *.
      Z.div_mod_to_equations. lia. }
    hide10t BKs.
    assert (PV8 : pv mod 8 = 0) by (clear - A16s Epv; Z.div_mod_to_equations; lia).
    (* the stream's 112 bytes inside its block, once (every block-fact call below reads them) *)
    assert (PVB1 : Asb <= pv) by (clear - Epv; lia).
    assert (PVB2 : pv + 112 <= Asb + ksb) by (clear - Epv Hssz; lia).
    assert (PV0 : 0 <= pv) by (clear - Epv BKs0; lia).
    assert (PV60 : pv + 112 <= 2 ^ 60) by (clear - PVB2 BTs AH; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP (In_LBa_l _ _ _ _ HsL) PVB1 PVB2 ltac:(clear; lia))
      as (SZP & AWP & RPV & WPV).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP)
      as SZ0P.
    assert (SHP : forall k, 0 <= k < 14 -> u8ro psegs m (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (A20_kitPA.shz0_gran20 m pv 112 k SZ0P PV8 PV0 PV60 ltac:(clear - Hk; lia)
                                ltac:(clear - Hk; lia))).
    assert (RSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv; Z.div_mod_to_equations; lia. }
    (* ---- target_run's frame: the three words the piece reads ---- *)
    pose proof (aframe_loA _ _ _ _ _ _ _ _ _ _ FRM) as FLO.
    assert (C136 : rw_cells psegs m (sp + 136) [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24)); C8 (wz (zlength inb));
                                             C8 (wz (pv + 8)); C8 (wz (Z.shiftr (pv + 32) 3 + SHB));
                                             C8 (wz (Z.shiftr (pv + 8) 3 + SHB))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 6 (A_tr_closeA.rw_cells_skipA _ _ _ 17 FLO)).
    assert (C248 : rw_cells psegs m (sp + 248) [C8 (wz (pv + 32))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO)).
    assert (C424 : rw_cells psegs m (sp + 424) [C8 (wz (ax_424 XS))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FLO)).
    (* ---- the cursors ---- *)
    pose proof CUR as (CNI & CAI & CNO & CAO).
    assert (SPR : 2 ^ 32 <= sp /\ sp + 704 <= 2 ^ 47) by (subst sp; unfold ARM_STACK_A in *; lia).
    assert (SP0 : 0 <= sp) by (clear - SPR; lia).
    assert (ES : sp = ac_s1 F) by (subst sp; unfold A_TRF_SIZE in ESP; lia).
    pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)) as CAPR. pose proof (Z.mod_pos_bound bb 7 ltac:(lia)) as FLR.
    fold cap fl in CAPR, FLR.
    (* ==== a10o_s7: the shadow checks, the op index parked at the frame's word 496 ; dsl_note ==== *)
    unfold A10_modelA.p10A_tailM. cbv zeta.
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s7 FR fc sp (V_A F) _ RNG m pv (zlength inb) cap (cap - zlength (zr_output zr))
              (zlength inb - zr_consumed zr) hn (wz (zr_rc zr)) (wz fl) (wz (Z.of_N 10%N)) (wz (ax_424 XS))).
    { exact ZB. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { clear - INL. zl10t. lia. }
    { clear - ZOR. zl10t. lia. }
    { clear - CAPR. lia. }
    { clear - ZCR INL. zl10t. lia. }
    { exact HNR. }
    { exact MI. }
    { exact C136. }
    { exact C248. }
    { exact C424. }
    { exact CAI. }
    { exact CAO. }
    { exact (SHP 1 ltac:(lia)). }
    { exact (SHP 4 ltac:(lia)). }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV| lia| lia]. }
    { exact RSH. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    intros m5 MU5 WM5 MI5 N424.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ---- the frame at m5: the scratch word 496 holds the op index (      's AFrameWA) ; the invariant at m5: one
            word of the frame rewritten (      's A8_axA.ax8A_wrW) ---- *)
    set (X5 := AFrameWA.ascr_set424 X4 (Z.of_N 10%N)) in *.
    assert (AF5 : aframeA F T X5 (wz hn) sn stw h2 fsv m5).
    { apply (AFrameWA.aframe_set424A F T X4 (wz hn) sn stw h2 fsv m m5 (Z.of_N 10%N));
        [ unfold aframeA; rewrite <- ES; exact FRM | rewrite <- ES; exact MU5 | exact WM5 | rewrite <- ES; exact N424 ]. }
    assert (FRM5 : rw_cells psegs m5 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv))
      by (unfold aframeA in AF5; rewrite <- ES in AF5; exact AF5).
    assert (AX5 : AX8 F RNG m0 d0 d4 LA2 LBL ps sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv) K d4 s m5 c [] errv).
    { eapply (ax8A_wrW LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full A_libfullA.lr_arena_full
                GS_FRAME ACI_FILE ACI_BUF F RNG m0 d0 d4 LA2 LBL ps sp _ _ K d4 s m m5 c [] errv _ []);
        [exact AX| exact AOK2| exact LEN4| exact MU5| exact WM5| exact MI5| | intros iv []| exact FRM5| ].
      - constructor; [left; cbn [fst snd]; subst sp; lia|]. constructor.
      - rewrite !(aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    pose proof AX5 as (MO5 & FRM5' & FSZ5 & _ & PR05 & _ & _ & _ & _ & _ & _ & _ & _ & _).
    (* ==== the note: "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n" (the opened note site) ==== *)
    set (wb := DslZlib.WB_OF hn).
    assert (WBR : -2^31 <= wb < 2^31).
    { unfold wb, DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    set (line1 := dpush_lineA wb fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)).
    change (DslBytes.s "def_push wb=" ++ sdecZ (DslZlib.WB_OF hn) ++ DslBytes.s " flush=" ++ sdecZ fl
            ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc="
            ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl) with line1.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (OB4 : d_out_bytes d4 + 239 < 2^63).
    { pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG d4 s m5 c LA2 LBL errv ZF_def_push_wb line1
                [PA_i wb; PA_i fl; PA_lu (zlength inb); PA_lu cap; PA_i (zr_rc zr);
                 PA_lu (zlength inb - zr_consumed zr)]
                A10_segA.A_FMT_def_push10 sp []).
      - exact AOK2.
      - exact FP2.
      - exact MO5.
      - exact SMF0.
      - exact SMF3.
      - change (ac_sp F) with (ac_sp F). subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - change (ac_sp F) with (ac_sp F). zl10t. cbn [length Z.of_nat]. subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [lia| split; [cbn [length Z.of_nat]; lia| intros i Hi; cbn [length] in Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply A8_tailA.arg_iA; [exact WBR| reflexivity]|].
        split; [apply A8_tailA.arg_iA; [lia| reflexivity]|].
        split; [split; [clear - INL; zl10t; lia| rewrite unsigned_lit by (clear - INL; zl10t; lia); reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [apply A8_tailA.arg_iA; [exact RCR| reflexivity]|].
        split; [split; [clear - INL ZCR; zl10t; lia| rewrite unsigned_lit by (clear - INL ZCR; zl10t; lia); reflexivity]| exact I].
      - unfold line1, dpush_lineA, nl. apply A10_zlines.zline_def_push; zl10t; lia.
      - vm_compute. reflexivity.
      - exact (dpush_line_lenA _ _ _ _ _ _).
      - exact (dpush_line_bytesA _ _ _ _ _ _).
      - exact OB4.
      - exact FC. }
    cbv beta. intros [u5 d5] sN1 RNG5 ms5 (FPLE5 & PO5).
    destruct PO5 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR5 & fc5 & m6 & ->
                     & FC5 & ED5 & MO6 & PR56 & MU56 & WM56 & KP56).
    cbn [snd] in ED5. subst d5. cbn [fst snd].
    pose proof MO6 as (_ & _ & _ & _ & SCR6 & HP6 & _).
    fold (LBa F LA2 LBL) in HP6.
    pose proof MO5 as (_ & _ & _ & _ & _ & HP5 & _). fold (LBa F ([] ++ LA2) LBL) in HP5. cbn [app] in HP5.
    assert (FP5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG5) by (fpAk FPLE5; exact FP2).
    pose proof FP5 as (FSTK5 & _ & FIMG5 & _).
    (* ---- the scratch: sc_out = DO, its block, its cell (scratch_okA at m6) ---- *)
    pose proof SCR6 as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3s & B4s & k1 & k2 & k3 & ELA' & _ & COUT6
                        & _).
    assert (EB2 : B2 = DO - 16).
    { rewrite ELA in ELA'. apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'. cbn [rev app] in ELA'.
      injection ELA'. intros. lia. }
    subst B2. replace (DO - 16 + 16) with DO in COUT6 by lia.
    assert (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA2 LBL m6 _ HP6 HoL) as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKo, BTo. cbn [fst snd] in BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKo.
    hide10t BKo.
    assert (DOR : AddrA.img_hi + 16 <= DO /\ DO + 16384 <= ATOP) by (unfold HIDE10t in BKo; clear - BKo BTo; lia).
    (* ---- the produced bytes at m6: OUT at m, kept by s7's store and by the note ---- *)
    set (out := zr_output zr) in *.
    assert (BYm : bytes_at psegs m DO (to_bytes out)).
    { destruct (proj1 (Startup_kit.rw_cells_app psegs m DO
                         [CB (length out) (to_bytes out)] [CB (Z.to_nat (cap - zlength out)) junk]) OUT) as [O1 _].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at psegs m DO _ O1) as X.
      cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X. }
    assert (LOUT : Z.of_nat (length (to_bytes out)) = zlength out)
      by (unfold to_bytes; rewrite length_map; reflexivity).
    assert (BY5 : bytes_at psegs m5 DO (to_bytes out)).
    { eapply bytes_at_transport; [exact BYm| exact MU5|]. rewrite LOUT. cbn [disjoint_from].
      subst sp. unfold ARM_STACK_A in *. clear - DOR ALO ALS ZOR CAPR TOP AL AH. zl10t. repeat split; lia. }
    assert (BY6 : bytes_at psegs m6 DO (to_bytes out)).
    { eapply (note_heapk10 F LA2 LBL RNG _ m5 m6 sp (p2, DO - 16, 16400)); [exact AOK2| | exact HP5| exact HoL
             | exact MU56| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; rewrite LOUT; zl10t; lia| exact BY5].
      change (ac_sp F) with (ac_sp F). subst sp. lia. }
    (* the payload's footprint and shadow at m6 (the heap's block facts) *)
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m6 p2 (DO - 16) 16400 DO 16384 HP6 (In_LBa_l _ _ _ _ HoL)
                ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RDO & WDO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WDO.
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia;
          change (2 ^ 3) with 8; lia).
    rewrite !SHD in WDO.
    assert (OL0 : 0 <= zlength out) by (clear; zl10t; lia).
    (* ---- the frame at m6 (the note kept every byte at or above sp) ---- *)
    assert (FRM6f : rw_cells psegs m6 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv))
      by exact (keep_cells20 m5 m6 sp sp _ SP0 (Z.le_refl _) KP56 FRM5').
    (* ==== a10o_s8: back from the note: dsl_report(V, "def_push", rc, sc_out, produced) (the opened report site) ==== *)
    replace (cap - (cap - zlength out)) with (zlength out) by lia.
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s8 FR5 fc5 sp (V_A F) _ RNG5 m6 AddrA.p_target_run__51c DO (wz (zr_rc zr)) (wz (zlength out)));
      [ clear - DOR AH; lia | clear - SPR; lia | clear - SPR; lia | clear; lia | clear; lia
      | exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 (aframe_loA _ _ _ _ _ _ _ _ _ _ FRM6f)))
      | exact (proj1 COUT6)
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| |]; subst sp; unfold ARM_STACK_A in *;
          clear - ALS TOP; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMG5| |]; clear; lia | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (OB6 : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) + 239 < 2^63).
    { assert (E : d_out_bytes (A_nsiteS.vnote_dA true line1 d4) = d_out_bytes d4 + zlength line1).
      { unfold A_nsiteS.vnote_dA. destruct (d_terse d4); [reflexivity|]. destruct (262144 <? _); reflexivity. }
      rewrite E. pose proof (dpush_line_lenA wb fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)) as LL.
      fold line1 in LL.
      pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (RSITE F RNG5 (A_nsiteS.vnote_dA true line1 d4) sN1 m6 _ LA2 LBL errv (DslBytes.s "def_push"%string) out
                A10_segA.A_W_def_push10 DO (zr_rc zr) sp (wz (zr_rc zr))).
      - exact AOK2.
      - exact FP5.
      - exact MO6.
      - exact SMF0.
      - exact SMF3.
      - change (ac_sp F) with (ac_sp F). subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - change (ac_sp F) with (ac_sp F). subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - vm_compute. reflexivity.
      - unfold zlength. cbn. lia.
      - exact RCR.
      - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
        rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
      - exact OUTB.
      - exact BY6.
      - intros NZ. exact (proj1 (A_ksiteA.blk_factsK AI _ _ _ _ m6 p2 (DO - 16) 16400 DO (zlength out) HP6
                                   (In_LBa_l _ _ _ _ HoL) ltac:(lia) ltac:(lia) NZ)).
      - lia.
      - lia.
      - left. change (ac_lo F) with (ac_lo F). lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RDO| lia| lia].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WDO| |].
        + rewrite shadow_of_div. clear - DOR. unfold SHB. Z.div_mod_to_equations. lia.
        + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - DOR OL0 ZOR CAPR. unfold SHB. Z.div_mod_to_equations. lia.
      - exact OB6.
      - exact FC5. }
    cbv beta. intros [u6 d6] sN2 RNG6 ms6 (FPLE6 & PO6).
    destruct PO6 as (o0 & o1 & o2 & o3 & o4 & o5 & o6 & o7 & o8 & o9 & o10 & o11 & o12 & o13 & o14 & FR6 & fc6 & m7 & ->
                     & FC6 & ED6 & MO7 & PR67 & MU67 & WM67 & KP67).
    cbn [snd] in ED6. subst d6. cbn [fst snd].
    pose proof MO7 as (_ & _ & _ & _ & _ & HP7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
    fold (LBa F LA2 LBL) in HP7.
    fptr_as FPLE5 FPLE6 FPLE5_6.
    pose proof (ltac:(fpAk FPLE5_6; exact FP2) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG6) as FP6.
    pose proof FP6 as (FSTK6 & _ & FIMG6 & _).
    (* ---- the stream's z_stream cells: at m (srep_defA's zsrepA), kept to m7 (the frame store, then two notes) ---- *)
    assert (KEEP3 : forall A cs, Asb <= A -> A + Z.of_nat (cells_size cs) <= Asb + ksb ->
                    rw_cells psegs m A cs -> rw_cells psegs m7 A cs).
    { intros A cs H1 H2 RC.
      assert (RC5 : rw_cells psegs m5 A cs).
      { apply (ShadowKitA.rw_cells_munch psegs _ m m5 A cs RC MU5). intros x Hx. cbn [outside].
        unfold HIDE10t in BKs. subst sp. unfold ARM_STACK_A in *. clear - Hx H1 H2 BKs BTs ALO ALS AL AH.
        repeat split; lia. }
      assert (RC6 : rw_cells psegs m6 A cs).
      { eapply (heap_cells_keep10 F LA2 LBL RNG _ m5 m6 sp (psb, Asb, ksb));
          [exact AOK2| | exact HP5| exact HsL| exact MU56| unfold ab3_addr; cbn; clear - H1; lia
          | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact RC5].
        change (ac_sp F) with (ac_sp F). subst sp. clear; lia. }
      eapply (heap_cells_keep10 F LA2 LBL RNG5 _ m6 m7 sp (psb, Asb, ksb));
        [exact AOK2| | exact HP6| exact HsL| exact MU67| unfold ab3_addr; cbn; clear - H1; lia
        | unfold ab3_addr, ab3_size; cbn; clear - H2; lia| exact RC6].
      change (ac_sp F) with (ac_sp F). subst sp. clear; lia. }
    set (z := zr_strm zr) in *.
    pose proof SRI as SRI'.
    unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz, ZdRepA.srep_defA0_hz, ZdRepA.srep_defA_at_hz in SRI'.
    destruct SRI' as (ds2 & _ & (SS & pp0 & gh0 & ZSm & _) & _).
    destruct ZSm as (_ & _ & _ & _ & ZcTI & ZcTO & ZcDT & ZcAD & ZcMS & _ & ZcRI & ZcRO & ZcRA & ZcRD & _).
    assert (TI7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__total_in) [C8 (Z_to_bv 64 (zs_total_in z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcTI]).
    assert (TO7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__total_out) [C8 (Z_to_bv 64 (zs_total_out z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcTO]).
    assert (DT7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__data_type) [C4 (Z_to_bv 64 (zs_data_type z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcDT]).
    assert (AD7 : rw_cells psegs m7 (pv + AddrA.o_z_stream__adler) [C8 (Z_to_bv 64 (zs_adler z))])
      by (apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcAD]).
    (* the stream's shadow and footprint at m7 (the heap's block facts) *)
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m7 psb Asb ksb pv 112 HP7 (In_LBa_l _ _ _ _ HsL) PVB1 PVB2
                ltac:(clear; lia)) as (SZP7 & _ & RPV7 & WPV7).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m7 pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP7) as SZ0P7.
    assert (SHP7 : forall k, 0 <= k < 14 -> u8ro psegs m7 (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (A20_kitPA.shz0_gran20 m7 pv 112 k SZ0P7 PV8 PV0 PV60 ltac:(clear - Hk; lia)
                                ltac:(clear - Hk; lia))).
    assert (RSH7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG6 (Z.shiftr pv 3 + SHB) 14).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV7.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV7| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv; Z.div_mod_to_equations; lia. }
    (* ---- the frame at m7 (the report kept every byte at or above sp) ---- *)
    assert (FRM7f : rw_cells psegs m7 sp (aframe_cells (ac_fr F) T X5 (wz hn) sn stw h2 fsv))
      by exact (keep_cells20 m6 m7 sp sp _ SP0 (Z.le_refl _) KP67 FRM6f).
    (* ==== a10o_s9: note_counters inlined: total_in, total_out, adler, data_type ; dsl_note ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    apply A_zallocA.implMDA_prefix.
    eapply (A10_segA.a10o_s9 FR6 fc6 sp (V_A F) _ RNG6 m7 pv (zs_data_type z) (Z_to_bv 64 (zs_total_in z))
              (Z_to_bv 64 (zs_total_out z)) (Z_to_bv 64 (zs_adler z))).
    { exact ZB. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { exact ZcRD. }
    { exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 57 (aframe_loA _ _ _ _ _ _ _ _ _ _ FRM7f))). }
    { exact (proj1 TI7). }
    { exact (proj1 TO7). }
    { exact (proj1 DT7). }
    { exact (proj1 AD7). }
    { exact (SHP7 2 ltac:(lia)). }
    { exact (SHP7 5 ltac:(lia)). }
    { exact (SHP7 12 ltac:(lia)). }
    { exact (SHP7 11 ltac:(lia)). }
    { exact RPV7. }
    { exact RSH7. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK6| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    set (rline := report_line (DslBytes.s "def_push"%string) (zr_rc zr) out) in *.
    assert (OB7 : d_out_bytes (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) + 239 < 2^63).
    { assert (E : forall l (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l).
      { intros l d. unfold A_nsiteS.vnote_dA. destruct (d_terse d); [reflexivity|]. destruct (262144 <? _); reflexivity. }
      rewrite !E. pose proof (dpush_line_lenA wb fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)) as LL.
      fold line1 in LL.
      pose proof (ATopKitA.report_line_lenA (DslBytes.s "def_push"%string) (zr_rc zr) out ltac:(cbn; lia)) as LR.
      fold rline in LR.
      pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG6 (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)) sN2 m7 _ LA2 LBL errv
                ZF_tin (cnt_lineA z) [PA_lu (zs_total_in z); PA_lu (zs_total_out z); PA_lu (zs_adler z);
                                                 PA_i (zs_data_type z)]
                A10_segA.A_FMT_counters10 sp []).
      - exact AOK2.
      - exact FP6.
      - exact MO7.
      - exact SMF0.
      - exact SMF3.
      - change (ac_sp F) with (ac_sp F). subst sp. clear - ALS. unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - change (ac_sp F) with (ac_sp F). zl10t. cbn [length Z.of_nat]. subst sp. lia.
      - subst sp. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. split; [lia| split; [cbn [length Z.of_nat]; lia| intros i Hi; cbn [length] in Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [apply A8_tailA.arg_iA; [exact ZcRD| reflexivity]| exact I].
      - unfold cnt_lineA, nl. apply A_notecntL.zline_tin; lia.
      - vm_compute. reflexivity.
      - exact (cnt_lineA_len z).
      - exact (cnt_lineA_bytes z).
      - exact OB7.
      - exact FC6. }
    cbv beta. intros [u7 d7] sN3 RNG7 ms7 (FPLE7 & PO7).
    destruct PO7 as (q0 & q1' & q2' & q3' & q4' & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & FR7 & fc7 & m8 & ->
                     & FC7 & ED7 & MO8 & PR78 & MU78 & WM78 & KP78).
    cbn [snd] in ED7. subst d7. cbn [fst snd].
    pose proof MO8 as (_ & _ & _ & _ & _ & HP8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI8 & _ & _ & _ & _ & _ & _ & GLOB8
                       & _).
    fold (LBa F LA2 LBL) in HP8.
    fptr_as FPLE5_6 FPLE7 FPLE5_7.
    pose proof (ltac:(fpAk FPLE5_7; exact FP2) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fpA F RNG7) as FP7.
    pose proof FP7 as (FSTK7 & _ & FIMG7 & _).
    (* ---- s->msg's cell at m8 (kept from m), its shadow byte and footprint (the heap's block facts at m8) ---- *)
    destruct ZcMS as (ma & ZMg & ZcMSc).
    assert (MC8 : rw_cells psegs m8 (pv + 48) [C8 (wz (ma mod 2^64))]).
    { rewrite <- wz_mod10.
      eapply (heap_cells_keep10 F LA2 LBL RNG6 _ m7 m8 sp (psb, Asb, ksb));
        [exact AOK2| | exact HP7| exact HsL| exact MU78| unfold ab3_addr; cbn; clear - PVB1; lia
        | unfold ab3_addr, ab3_size; cbn; clear - PVB2; lia
        | apply KEEP3; [clear - PVB1; lia| cbn; clear - PVB2; lia| exact ZcMSc]].
      change (ac_sp F) with (ac_sp F). subst sp. clear; lia. }
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m8 psb Asb ksb pv 112 HP8 (In_LBa_l _ _ _ _ HsL) PVB1 PVB2
                ltac:(clear; lia)) as (SZP8 & _ & RPV8 & WPV8).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m8 pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) PV0 ltac:(clear; lia) SZP8) as SZ0P8.
    assert (MSH8 : u8ro psegs m8 (shadow_of (pv + 48)) [Z_to_bv 8 0])
      by exact (A20_kitPA.shz0_gran20 m8 pv 112 6 SZ0P8 PV8 PV0 PV60 ltac:(clear; lia) ltac:(clear; lia)).
    assert (RMS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG7 (shadow_of (pv + 48)) 1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV8.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV8| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PV8 BKs0 Epv;
          Z.div_mod_to_equations; lia. }
    assert (MSGN : zs_msg z = MSG_NULL -> ma mod 2^64 = 0).
    { intros EN. destruct ZMg as [[_ E0]|(err & EE & ER & _)]; [rewrite E0; reflexivity|].
      exfalso. rewrite EN in EE. revert EE. unfold MSG_NULL, MSG_ERR.
      assert (B : ((err <? -6) || (2 <? err))%bool = false) by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
      rewrite B. lia. }
    assert (MSGT : zs_msg z <> MSG_NULL -> 0 < ma mod 2^64
                   /\ A_notemsgS.msg_strA m8 (ma mod 2^64) (ZApiMisc.zmsg (zs_msg z))).
    { intros NN. destruct ZMg as [[EN _]|(err & EE & ER & CL)]; [exfalso; exact (NN EN)|].
      rewrite EE. exact (ZERRA m8 err ma MI8 GLOB8 ER CL). }
    set (cline := cnt_lineA z) in *.
    assert (OB8 : d_out_bytes (A_nsiteS.vnote_dA true cline (A_nsiteS.vnote_dA true rline (A_nsiteS.vnote_dA true line1 d4)))
                  + 239 < 2^63).
    { assert (E : forall l (d : DS), d_out_bytes (A_nsiteS.vnote_dA true l d) = d_out_bytes d + zlength l).
      { intros l d. unfold A_nsiteS.vnote_dA. destruct (d_terse d); [reflexivity|]. destruct (262144 <? _); reflexivity. }
      rewrite !E. pose proof (dpush_line_lenA wb fl (zlength inb) cap (zr_rc zr) (zlength inb - zr_consumed zr)) as LL.
      fold line1 in LL.
      pose proof (ATopKitA.report_line_lenA (DslBytes.s "def_push"%string) (zr_rc zr) out ltac:(cbn; lia)) as LR.
      fold rline in LR. pose proof (cnt_lineA_len z) as LC. fold cline in LC.
      pose proof (mfa_out_bytes _ _ _ MFT) as X. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    exact (p10o_tailA_rest F RNG0 RNG m00 m0 d00 d0 d4 LA2 LBL ps K KT s m c errv slot hn ds' zr pv inb b0 b1 bb DI DO LA0 p1 p2 p3 p4 A3 A4 T XS sn stw h2 fsv s0 y1 t0 t1 t2 w10 w11 w12 w13 w14 w15 w17 t3 t4 t5 t6 FR fc junk AOK ESP FP FPLE FSV AX PR00 AFK0 MFT KT0 ROOM PROG0 RSV SLT NTH PWSL HNR ELA RCR CUR OUT ZCR ZOR OUTB INL B0R B1R BBR FC AOK2 MO FRM FSZ SPL4 PR0m DI0 PWS FP2 HP HA LX MI A32 ALO ALS AAB AB47 FR32 INBF TOP FKR FKA VFK SMF3 UZ2 UZ1 RV VIM VAB SMF0 SMF32 ATR AL AH FSTK2 FIMG2 SLOTS LEN4 SLT' NTHi PWSi HPV psb Asb ksb Hsblk Epv Hssz SRI HsL ABR BKs K0s BTs A16s BKs0 ZB PV8 PVB1 PVB2 PV0 PV60 SZP AWP RPV WPV SZ0P SHP RSH FLO C136 C248 C424 CNI CAI CNO CAO SPR SP0 ES CAPR FLR m5 MU5 WM5 MI5 N424 AF5 FRM5 AX5 MO5 FRM5' FSZ5 PR05 WBR RM1 RM2 RM3 OB4 u5 sN1 RNG5 FPLE5 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 FR5 fc5 m6 FC5 MO6 PR56 MU56 WM56 KP56 SCR6 HP6 HP5 FP5 FSTK5 FIMG5 LA0' q1 q2 q3 q4 B1 B3s B4s k1 k2 k3 COUT6 ELA' HoL BKo BTo DOR BYm LOUT BY5 BY6 RDO WDO SHD OL0 FRM6f OB6 u6 sN2 RNG6 FPLE6 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 FR6 fc6 m7 FC6 MO7 PR67 MU67 WM67 KP67 HP7 MI7 FPLE5_6 FP6 FSTK6 FIMG6 KEEP3 ds2 SS pp0 gh0 ZcTI ZcTO ZcDT ZcAD ma ZMg ZcMSc ZcRI ZcRO ZcRA ZcRD TI7 TO7 DT7 AD7 SZP7 RPV7 WPV7 SZ0P7 SHP7 RSH7 FRM7f OB7 u7 sN3 RNG7 FPLE7 q0 q1' q2' q3' q4' q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 FR7 fc7 m8 FC7 MO8 PR78 MU78 WM78 KP78 HP8 MI8 GLOB8 FPLE5_7 FP7 FSTK7 FIMG7 MC8 SZP8 RPV8 WPV8 SZ0P8 MSH8 RMS8 MSGN MSGT OB8).
  Qed.
End P10D.
