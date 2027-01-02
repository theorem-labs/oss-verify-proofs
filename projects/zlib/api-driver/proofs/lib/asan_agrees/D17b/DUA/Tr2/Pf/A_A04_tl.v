(*           (               )            (          , row A_A04,             ; api r2         , ASan pin         , lps
   7706b902): D17b/DUA/Tr2/Pf/A_A04_tl.v = ARM 4's TAIL on r2: back from deflateParams to the shared tail's clamp.
   BASE:           's relabel/e11/D17b/DUA/Tr2/Sp/A4_tlA.v (        D17b/DUA/Sp/A4_tlA.v, 0 replay lines), by
                   the e11 header's Require list with DU.Sp.A4 dropped (its four names are restated in Pf/A_A04_line)
   and the 11-15 route texts Tr2/Sp/A4_segA / A4_curA replaced by Pf/A_A04_walk / A_A04_cur; KEPT unchanged: blk_ivlsT,
   pend_cellsT, tail_m4T, C8_detT, arg_iT, arg_lwT, srep_msgT, nm_line_lenT, wz_modT, rc_ok_modT, loc_slice4, the
   Section Tl4A head and hypotheses (the RA-1 instance: LIB = LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA
   ZtRepA.trepA ZtRepA.tfpA, hp = LibRepA.hpA), callpreT, slice_anyT, heap_noteT (no code point, no frame).
   RESTATED over the r2 walk (Pf/A_A04_walk: a4A_r, a4A_pend, a4A_n, a4A_m, a4A_mr, a4A_x, a4A_p0), the r2 frame
   (ArmStmtA.aframeA, AFrameWA) and the r2 register file (s6 = SHB, s7 = the fake frame's shadow address, s10 = V):
   - [pend4A]: the frame is aframeA (11-15: a raw [fr]); level / strategy at words 152 / 248 (ax_152 / ax_248);
     &pend / &bits at words 232 / 224; rc is STORED into word 248 before dsl_note (11-15 kept rc in s5): the
     continuation gets aframeA at (AFrameWA.ascr_set248 X rc) and munch over the extra [S1 + 248, S1 + 256).
   - [fin4A]: a4A_n reads the words 160 / 168 / 176 / 248 (premises on ax_160 / ax_168 / ax_176 / ax_248), a4A_x the
     words 248 / 424 / 456; the exit at A4_EXIT has s2 = s, s3 = the cap, s4 = ax_424 X (the op index), s5 = s + 24's
     shadow address, s6 = SHB, s7 = the fake frame's shadow address, s8 = rc_ok, s10 = V (11-15: s5 = word 496,
     s8 = SHB, s9 = 1).
   Each of the two closes over a FIXED set of Section hypotheses (Proof using; the 11-15 sets):
     pend4A: GS_ACI ACI_FILE ACI_BUF PEND; fin4A: GS_ACI ACI_FILE ACI_BUF NSITE REFILE REPORT NMSG FHB ZERRA.
   PROOFS: pend4A = e11's with a4A_r / a4A_pend at the r2 words (aframe_wordA 28 / 29 / 19 / 31), and after a4A_pend's
   store one more close: AFrameWA.aframe_set248A, AFrameWA.stk_frame_wA, A4_ubA.minvc_vw4u (d, c unchanged),
   ASpPres.presFA_trans / presFA_weaken. fin4A = e11's by                 (exact replacements with counts): the frame
   reads by aframe_wordA (a4A_n: 20 / 21 / 22 / 31 / 59; a4A_x: 31 / 53 / 57) for the 11-15 aframe_slots4A, note_msg's
   entry registers, a4A_m without FB (the r2 walk's a4A_m does not mention it), SHR's first conjunct as SHB's value;
        lias over clear-restricted contexts, the a4A_x / NMSG calls one sentence per side goal. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdDeflRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA A_ksiteS LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_hsiteS A_hsiteA A_zallocA A_refileA A_refileS A_copyTA A8_tailA A_nsiteS A_rsiteS A_notemsgS A_ksiteA ShadowKitA ASegKitA ArmKitM1A ArmKitM2A A_rsiteA A_nsiteSo A_inllwA A4_ubA A_tr_closeA AFrameWA ASpPres AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A04_walk A_A04_cur A_A04_line.   (* r2 route *)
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
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** an interval list apart from [A0, A0 + n0), entry by entry *)
Lemma blk_ivlsT : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

(** deflatePending's cells hold the model's pending / bits on both outcomes (an error leaves the zeros the arm stored,
    and the model's values are 0 then; U's A11.pend_cells) *)
(* zlib 1.4 (      ,           ; board       ): the cells are written unless Z_STREAM_ERROR (ZdStmt2A's 1.4 post), over
   DeflateApi2.deflatePending14_m *)
Lemma pend_cellsT : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then wz 0 else wz p) = wz p /\ (if rcv =? Z_STREAM_ERROR then wz 0 else wz b) = wz b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.
(** the model's rest after the slot's re-file: the note, the output's report when there is some, note_msg, rc_ok *)
Definition tail_m4T (line : list Z) (rcv : Z) (out : list Z) (z : zstrm) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z :=
  bindD (znote psa_so set_so_psa line) (fun _ =>
  bindD (match out with
         | [] => DslPrimD.ret tt
         | b :: bs => zreport psa_so set_so_psa (DslBytes.s "  out"%string) rcv (b :: bs)
         end) (fun _ =>
  bindD (ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z) (fun _ =>
  DslPrimD.ret (rc_okZ rcv)))).

Lemma C8_detT : forall (m : mem) A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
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

(** the note's numeric arguments (A4A's arg_i4 / arg_lw4) *)
Lemma arg_iT : forall i, -2^31 <= i < 2^31 ->
  A_nsiteS.arg_staticA (wz i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i i).
Proof. intros i R. split; [exact R|]. rewrite unsigned_lit_wrap. apply A_copyTA.mod64_mod32CT. Qed.
Lemma arg_lwT : forall u, 0 <= u < 2^32 ->
  A_nsiteS.arg_staticA (wz (ASegKitA.lw32A u)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u u).
Proof.
  intros u R. destruct (ASegKitA.lw32A_range u R) as [R1 R2]. split; [exact R|]. rewrite unsigned_lit by lia. exact R2.
Qed.

(** the stream's msg cell, from its representation *)
Lemma srep_msgT : forall (m : mem) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  exists ma, ZdRepA.zmsg_defA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)].
Proof.
  intros m L HA pv z ds SR.
  unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz, ZdRepA.srep_defA0_hz, ZdRepA.srep_defA_at_hz in SR.
  destruct SR as (ds2 & _ & (S & p & gh & ZS & _) & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MC) & _).
  exists ma. split; [exact ZM| exact MC].
Qed.

(** note_msg's line is at most one clipped line (A_setdictA's nm_line_lenSD, through A_rsiteA's report line) *)
Lemma nm_line_lenT : forall z, zlength (A_notemsgS.nm_lineA z) <= 239.
Proof.
  intros z. unfold A_notemsgS.nm_lineA. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - exact (proj2 (A_rsiteA.rpt_line_length (DslBytes.s "  msg"%string) 0 (ZApiMisc.zmsg (zs_msg z))
                    ltac:(vm_compute; discriminate))).
Qed.

Lemma wz_modT : forall x, Z_to_bv 64 x = Z_to_bv 64 (x mod 2^64).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Zmod_mod. reflexivity.
Qed.

(** rc as the u64 s5 holds, and the exit's verdict *)
Lemma rc_ok_modT : forall r, -2^31 <= r < 2^31 -> (if r mod 2^64 =? 0 then 0 else 1) = rc_okZ r.
Proof.
  intros r R. unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR.
  destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|].
  destruct (Z.eqb_spec (r mod 2^64) 0) as [E|E]; [| reflexivity].
  exfalso. apply NZ. destruct (Z.ltb_spec r 0) as [L|L].
  - rewrite <- (Z.mod_add r 1 (2^64)) in E by lia. rewrite Z.mod_small in E by lia. lia.
  - rewrite Z.mod_small in E by lia. exact E.
Qed.

(** a 4-byte local of target_run's fake frame FB at offset [o] (pend at 128, bits at 144) as deflatePending's slice:
    its shadow byte 4 (unpoisoned), the shadow bytes FB's + 12 .. + 23 mapped (both locals' 64-byte windows lie
    there: the frame is 32-aligned), its footprint. NEW (arm 7's dlen_slice7 with the offset a variable) *)
Lemma loc_slice4 : forall {rc : runConstT} RNG (m : mem) FB o,
  FB mod 32 = 0 -> amem_rng FB 512 -> (o = 128 \/ o = 144) ->
  u8ro psegs m (shadow_of FB + o / 8) [Z_to_bv 8 4] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 12) 12 ->
  rng RNG (FB + o) 4 -> rng RNG (shadow_of FB) 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + o) 4.
Proof.
  intros rc RNG m FB o F32 AMB HO U MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA.
  intros P n H1 H2 H3.
  assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
  assert (O8 : o mod 8 = 0 /\ 128 <= o <= 144) by (destruct HO as [-> | ->]; split; [reflexivity| lia| reflexivity| lia]).
  assert (SP : shadow_of P = shadow_of FB + o / 8)
    by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47 O8; Z.div_mod_to_equations; lia).
  split; [| split; [| split]].
  - exists 4. split.
    + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 F32 O8. Z.div_mod_to_equations. lia.
    + unfold shz_bytes.
      assert (NS : nshz P n = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32 O8; Z.div_mod_to_equations; lia).
        rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
    assert (RB : exists R, R = 64 * ((FB + o) / 64)) by (eexists; reflexivity).
    destruct RB as (R & RE).
    assert (RB : FB + 96 <= R <= FB + o /\ R + 64 >= FB + o + 4 /\ R mod 64 = 0)
      by (subst R; clear - F32 F47 O8; Z.div_mod_to_equations; lia).
    clear RE.
    exists R, (R + 64).
    split; [exact (proj2 (proj2 RB))|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|].
    unfold shw. replace (R + 64 - R) with 64 by lia.
    assert (NS : Z.of_nat (nshz R 64) = 8).
    { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
    rewrite NS.
    assert (SR : shadow_of FB + 12 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 24)
      by (rewrite !shadow_of_div; clear - RB F32 F47 O8; Z.div_mod_to_equations; lia).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
    assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
      by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
    split; [lia|]. split; [lia|].
    intros i Hi. unfold wview. destruct (m (Mem.wa (shadow_of R + i))) eqn:E; [discriminate|].
    exfalso. refine (MAP (Mem.wa (shadow_of R + i)) _ E).
    rewrite Mem.wa_unsigned; lia.
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
      rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47 O8; Z.div_mod_to_equations; lia.
Qed.

Section Tl4A.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A8_tailA.lr_frame_full.
  #[local] Abbreviation LR_VM := A8_tailA.lr_vm_full.
  (** the image ranges the closes read (A4A's) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** deflatePending's whole call (            's ZdStmt2A) *)
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  (** the sites: the note (      's), the report (A_rsiteS), note_msg (       's r1) *)
  Hypothesis NSITE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (**        's re-file (A_A04_cur.cur_closeA's: the cursors cleared keep the invariant) *)
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA hp AI glob_shzA.
  Hypothesis REPORT : A_rsiteS.report_siteA_stmt LIB hp AI glob_shzA.
  Hypothesis NMSG : A_notemsgS.note_msg_siteAo_stmt LIB hp AI glob_shzA.
  (** a live heap block lies apart from the fake region (FrameShA.frame_hb_a, as A_noteKeepA's FHB; the top gives it by
      FrameShA.frame_hb_AI_of). The note's write set names the whole fake region; the stream's cursor cells and sc_out's
      bytes must survive it *)
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  (** the texts a deflate stream's msg can point at (ZdRepA.zmsg_defA: z_errmsg's entries for -6 .. 2, Z_OK's "" among
      them since A_notemsgS r2), as note_msg's site reads them (A_notemsgS.msg_strA):        's A_zmsgA.zmsg_memerrA
      for each, the shadow and window from the instance's global shadow (as A_defnewA's MSTR). NOT PROVED here: image
      facts by computation, as A_msgbA (                ) *)
  Hypothesis ZERRA : forall (m : mem) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
      (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (MSG_ERR err)).

  (** a whole library call on a K_DEF slot from the arm's frame, with its free stack [lo, sp) (A8_tailA.a8A_callpreA
      with lo a parameter, so that the stack window stays warm for A_minvA) *)
  Lemma callpreT : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    LIBX m d (pws c) LA LBL HA ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> ac_sp F - ARM_STACK_A + STK <= sp -> sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    ZdRepA.srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds
    /\ ZdStmtA.zd_preA m lo (wz sp) ra fc STK
    /\ ZdStmtA.stk_apartA (bmapA (d_blocks d) LBL) pv ds lo (wz sp)
    /\ ZdStmtA.zd_fpA RNG m (bmapA (d_blocks d) LBL) pv ds (wz sp) STK
    /\ (exists bi, In bi (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr bi + 16 /\ 16 + 112 <= ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN').
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (def_blksA ds) -> bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegs m P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P n
                  /\ rng RNG P n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (A_ksiteA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact SRD|].
    split.
    { unfold ZdStmtA.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegs m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold ZdStmtA.stk_apartA, ZdStmtA.strm_ivlsA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsT. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold ZdStmtA.zd_fpA. rewrite unsigned_lit by lia.
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMG| |];
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmtF.IMG6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmtF.IMG6A_RLEN; lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMGS| |];
              rewrite !shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLO,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLEN, SHB; vm_compute; discriminate|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.

  (** r2: back from deflateParams (a0 = rc): a4A_r (s4 = rc ; s8 / s6 = &pend / &bits from the frame's words 232 /
      224) ; deflatePending(s, &pend, &bits) on target_run's two locals at FB + 128 / FB + 144 ; the invariant after
      the call (ONE close over the two locals and the free stack) ; a4A_pend: pend / bits read, the level and the
      strategy read from the frame's words 152 / 248, rc STORED INTO WORD 248 (ascr_set248; 11-15 kept rc in s5 and
      never wrote the frame), up to dsl_note's entry. The frame is the contract's aframeA; the continuation gets it
      with word 248 = rc *)
  Lemma pend4A : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (RNG : footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv rcv lv stv DO : Z)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (w24 w32 : word) (bs : list byte) (Q : machine_state -> Prop)
      (x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m c -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> -2^31 <= rcv < 2^31 ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> ax_152 X = lv -> ax_248 X = stv ->
    rw_cells psegs m (ac_fr F + 128) [C4 (wz 0)] -> rw_cells psegs m (ac_fr F + 144) [C4 (wz 0)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of (ac_fr F) + 12) 12 ->
    rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] -> 0 <= DO < 2^64 -> bytes_at psegs m DO bs ->
    Z.of_nat (length bs) <= 16384 ->
    (forall (prc pend pbits : Z) (m' : mem) (fc' : bv 32) (q5 q6 q7 q17 q28 q29 q30 q31 : word),
       DeflateApi2.deflatePending14_m ds = (prc, pend, pbits) -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
       MemInvAc LIB hp AI glob_shzA F RNG d s m' c -> frm0 fc' -> mem_inv psegs m' ->
       presFA AI F (winArmA F) m m' ->
       munch [(ac_fr F + 128, ac_fr F + 132); (ac_fr F + 144, ac_fr F + 148); (ac_lo F + 4096, ac_s1 F);
              (ac_s1 F + 248, ac_s1 F + 256)] m m' ->
       wmono psegs m m' ->
       rw_cells psegs m' (ac_fr F + 128) [C4 (wz pend)] -> rw_cells psegs m' (ac_fr F + 144) [C4 (wz pbits)] ->
       aframeA F T (AFrameWA.ascr_set248 X rcv) hv sn st h2 fsv m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 w24; C4 w32] ->
       rw_cells psegs m' AddrA.d_sc_out [C8 (wz DO)] -> bytes_at psegs m' DO bs ->
       evtF psegs RNG Q
         (MS (mkR (wz A_A04_walk.A4_RET_NOTE) (wz (ac_s1 F)) x3 x4 q5 q6 q7 x8 (wz (ac_s1 F)) (wz (V_A F))
                  (wz A_A04_walk.A_FMT_def_paramsA) (wz lv) (wz stv) (wz rcv) (wz (ASegKitA.lw32A pend)) (wz pbits) q17
                  (wz pv) x19 (wz rcv) x21 (wz (ac_fr F + 144)) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz (ac_fr F + 128))
                  x25 (wz (V_A F)) x27 q28 q29 q30 q31)
             FR (wz AddrA.f_dsl_note) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR (wz A_A04_walk.A4_RET_PARAMS) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz rcv) x11 x12 x13 x14
               x15 x16 x17 (wz pv) x19 x20 x21 x22 (wz (Z.shiftr (ac_fr F) 3 + SHB)) x24 x25 (wz (V_A F))
               x27 x28 x29 x30 x31)
          FR (ret_pc (wz A_A04_walk.A4_RET_PARAMS)) fc None m (seg_rom psegs)).
  Proof using GS_ACI ACI_FILE ACI_BUF PEND.
    intros F FR fc RNG d s m c slot z ds hn pv rcv lv stv DO T X hv sn st h2 fsv w24 w32 bs Q x3 x4 x5 x6 x7 x8 x11 x12
           x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x27 x28 x29 x30 x31
           AOK EFR0 FP MC FC SLT NTH PWS RCR FSV AF E152 E248 C128 C144 S16 S18 MAP C0 C24 SOC DOR OBA OBL K.
    subst lv stv.
    pose proof EFR0 as EFR. unfold A_TRF_SIZE in EFR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GS & VH & PEN').
    fold (LBa F LA LBL) in HP. destruct LR as (HA & LX).
    (* ---- target_run's fake frame: a client window below ATOP, 32-aligned, at least V's end long ---- *)
    pose proof VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FBK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FBK VSZ AL; lia).
    assert (AMB : amem_rng (ac_fr F) 512).
    { unfold amem_rng, SHB, HIGHMEM_LO. clear - FBK VSZ AH. destruct FBK as [B1|B1]; [left| right]; lia. }
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by (apply shadow_of_div).
    (* every heap block of the invariant: apart from the fake frame's first 1128 bytes, and below ATOP *)
    assert (BF : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 (ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + 1128 <= ab3_addr b)
                 /\ AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
        in D. cbn [fst snd] in D.
      unfold ab3_addr, ab3_size in R1, R2, R3 |- *. cbn [fst snd] in R1, R2, R3 |- *. clear - D R1 R3 VSZ AL. lia. }
    (* ---- r2: the frame words the tail reads: 224 / 232 (&bits / &pend), 152 / 248 (level / strategy) ---- *)
    assert (C224 : rw_cells psegs m (ac_s1 F + 224) [C8 (wz (ac_fr F + 144))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 28 ltac:(lia) AF).
    assert (C232 : rw_cells psegs m (ac_s1 F + 232) [C8 (wz (ac_fr F + 128))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv m 29 ltac:(lia) AF).
    (* ---- the call's premises (callpreT at lo = ac_lo F + 4096, sp = ac_s1 F) ---- *)
    destruct (callpreT F RNG d s m c LA LBL errv HA slot z ds hn pv (ac_lo F + 4096) (ac_s1 F)
                ZdStmt2A.PENDING_STACK_A (wz A_A04_walk.A4_RET_PEND) fc AOK FP MO LX SLT NTH PWS)
      as (SR & ZP & SA & ZF & (bi & Hbi & Epv & Hni));
      [ lia | unfold ZdStmt2A.PENDING_STACK_A; lia
      | unfold ZdStmt2A.PENDING_STACK_A; lia
      | unfold ZdStmt2A.PENDING_STACK_A, ARM_STACK_A; lia
      | lia
      | clear - A32 EFR; Z.div_mod_to_equations; lia | unfold A_A04_walk.A4_RET_PEND; vm_compute; reflexivity | exact FC | ].
    assert (BIL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileA.pay_arena_InA; exact Hbi).
    destruct (BF bi BIL) as (FBI & BIK & BIT).
    unfold ab3_addr, ab3_size in FBI, BIK, BIT, Epv, Hni.
    assert (U16 : u8ro psegs m (shadow_of (ac_fr F) + 128 / 8) [Z_to_bv 8 4]).
    { change (128 / 8) with 16. pose proof S16 as [[_ B16] _]. cbn [cells_bytes cbytes] in B16. rewrite app_nil_r in B16.
      exact B16. }
    assert (U18 : u8ro psegs m (shadow_of (ac_fr F) + 144 / 8) [Z_to_bv 8 4]).
    { change (144 / 8) with 18. pose proof S18 as [[_ B18] _]. cbn [cells_bytes cbytes] in B18. rewrite app_nil_r in B18.
      exact B18. }
    assert (RFS64 : rng RNG (shadow_of (ac_fr F)) 64)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]).
    destruct (DeflateApi2.deflatePending14_m ds) as [[prc pend] pbits] eqn:EPD.
    (* ==== a4A_r: s4 = rc ; s8 / s6 = &pend / &bits (frame words 232 / 224) ; deflatePending(s, &pend, &bits) ==== *)
    eapply (A_A04_walk.a4A_r FR fc (ac_s1 F) (V_A F) (ac_fr F) Q RNG m pv (wz rcv));
      [ lia | lia | exact C224 | exact C232
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (PEND RNG (bmapA (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ds := ds)
        (pendc := ac_fr F + 128) (bitsc := ac_fr F + 144) (jp := wz 0) (jb := wz 0);
        [ exact SR | exact ZP | exact SA | exact ZF | exact C128 | exact C144
        | clear - FR32; Z.div_mod_to_equations; lia | clear - FR32; Z.div_mod_to_equations; lia
        | clear - FBL; lia | clear - FBL; lia
        | left; clear - FBL ALO; lia | left; clear - FBL ALO; lia
        | left; lia
        | | exact (loc_slice4 RNG m (ac_fr F) 128 FR32 AMB (or_introl eq_refl) U16 MAP
                     ltac:(eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]) RFS64)
        | exact (loc_slice4 RNG m (ac_fr F) 144 FR32 AMB (or_intror eq_refl) U18 MAP
                     ltac:(eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]) RFS64) ].
      intros a Ha. split.
      - unfold fp_strmA. clear - Ha FBI Epv Hni. lia.
      - intros (b & blk & Hb & HL & Hr). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ HL) as HbL.
        destruct (BF blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as (FB1 & _).
        clear - Ha Hr FB1. lia. }
    cbv beta. intros msQ POQ. rewrite EPD in POQ. cbv beta iota in POQ.
    destruct POQ as (t0q & t1q & t2q & a1q & a2q & a3q & a4q & a5q & a6q & a7q & t3q & t4q & t5q & t6q & fcQ & mQ & -> & FRMQ
                     & RCRQ & MUQ & WMQ & MIQ & RTQ & STQ & SZQ & SREPQ & PDR & PBR & PCQ & BCQ).
    rewrite (unsigned_lit (ac_s1 F)) in MUQ, STQ, SZQ by lia.
    destruct (pend_cellsT ds prc pend pbits EPD) as [PCe BCe]. rewrite PCe in PCQ. rewrite BCe in BCQ.
    cbn [app] in MUQ.
    replace (ac_fr F + 128 + 4) with (ac_fr F + 132) in MUQ by lia.
    replace (ac_fr F + 144 + 4) with (ac_fr F + 148) in MUQ by lia.
    (* ---- the invariant after the call: ONE close over the call's write set (the two locals, the free stack),
            A_minvA r3's second footprint ---- *)
    set (WP := [(ac_fr F + 128, ac_fr F + 132); (ac_fr F + 144, ac_fr F + 148); (ac_lo F + 4096, ac_s1 F)]) in MUQ.
    assert (DJP : forall A0 n0, (A0 + n0 <= ac_fr F + 128 \/ ac_fr F + 132 <= A0) ->
                  (A0 + n0 <= ac_fr F + 144 \/ ac_fr F + 148 <= A0) ->
                  (A0 + n0 <= ac_lo F + 4096 \/ ac_s1 F <= A0) -> disjoint_from WP A0 n0).
    { intros A0 n0 H1 H2 H3. subst WP. cbn [disjoint_from]. split; [exact H1| split; [exact H2| split; [exact H3| exact I]]]. }
    assert (WAP : warmLA F WP []).
    { subst WP. apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_stk; [lia| lia|]. apply warmLA_nil. }
    assert (SIP : scr_ivsA LA []) by (intros iv []).
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as [STL STH].
    destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL ltac:(lia)) as [STa _].
    assert (STQF : stk psegs mQ (ac_lo F) (ac_sp F)).
    { assert (STa' : stk psegs mQ (ac_lo F) (ac_lo F + 4096)).
      { eapply stk_transport_disjoint; [exact STa| exact MUQ| exact WMQ|]. apply DJP; clear - FBL ALO ALS EFR; lia. }
      assert (STc' : stk psegs mQ (ac_s1 F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STH| exact MUQ| exact WMQ|]. apply DJP; clear - FBL ALO ALS EFR; lia. }
      eapply stk_merge; [eapply stk_merge; [exact STa'| exact STQ| clear - ALO ALS EFR; lia]| exact STc'
                        | clear - ALO ALS EFR; lia]. }
    assert (SOQ' : stdout_file mQ (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA WP m mQ); [exact SO| exact MUQ| exact WMQ| |];
        apply DJP; clear - FBL ALO ALS EFR AL; lia. }
    assert (SZQF : stk_shz0 psegs mQ (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZS |- *. eapply bytes_at_transport; [exact SZS| exact MUQ|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia). rewrite shadow_of_div.
      apply DJP; unfold ARM_STACK_A, SHB in *; clear - FBK VSZ AL AH ALO ALS AAB AB47 A32 EFR;
        Z.div_mod_to_equations; lia. }
    assert (SCRQ : scratch_okA mQ d LA).
    { eapply (A_hsiteA.scratch_okA_munchA WP m mQ d d LA); [exact SCR| reflexivity| exact MUQ| exact WMQ| | | | |].
      1-4: apply DJP; clear - FBL ALO ALS EFR AL; lia.
      intros b Hb.
      destruct (BF b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (D1 & D2 & D3).
      apply DJP; clear - D1 D2 D3 ALO ALS EFR; lia. }
    assert (VQ : VAT psegs mQ (V_A F) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MUQ| exact WMQ|]. rewrite vcells_size.
      apply DJP; unfold V_A, A_V_OFF, VSIZE; clear - FBL ALO ALS EFR; lia. }
    assert (MCQ : MemInvAc LIB hp AI glob_shzA F RNG d s mQ c).
    { apply (A_minvA.minvc_close_armLA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m mQ WP [] c c LA LBL errv MO AOK MUQ WMQ WAP SIP);
        [ exact MIQ | exact STQF | exact SOQ' | reflexivity | exact SZQF | exact SCRQ | exact VQ | exact REL | exact WF
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PRQ : presFA AI F (winArmA F) m mQ)
      by exact (A_minvA.presF_armLA AI F RNG s LA LBL m mQ WP [] HP AOK MUQ WMQ WAP SIP).
    (* ---- the cells the tail reads, across the call's write set ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _ & SCO & _).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    destruct (BF _ IN2) as (FB2 & B2K & B2T).
    unfold ab3_addr, ab3_size in FB2, B2K, B2T. cbn [fst snd] in FB2, B2K, B2T.
    assert (EDO : DO = A2 + 16).
    { pose proof (C8_detT m _ _ _ SOC (proj1 SCO)) as E. apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by lia. exact E. }
    subst DO.
    assert (AFQ : aframeA F T X hv sn st h2 fsv mQ).
    { unfold aframeA in AF |- *. eapply rw_cells_transport; [exact AF| exact MUQ| exact WMQ|].
      rewrite (AFrameWA.aframe_sizeA _ _ _ _ _ _ _ _ FSV).
      apply DJP; right; clear - FBL ALO ALS EFR; lia. }
    assert (C0Q : rw_cells psegs mQ pv [C8 (wz 0); C4 (wz 0)]).
    { eapply rw_cells_transport; [exact C0| exact MUQ| exact WMQ|]. cbn [cells_size csize].
      apply DJP; clear - FBI BIT Epv Hni ALO; lia. }
    assert (C24Q : rw_cells psegs mQ (pv + 24) [C8 w24; C4 w32]).
    { eapply rw_cells_transport; [exact C24| exact MUQ| exact WMQ|]. cbn [cells_size csize].
      apply DJP; clear - FBI BIT Epv Hni ALO; lia. }
    assert (SOQ : rw_cells psegs mQ AddrA.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOC| exact MUQ| exact WMQ|]. cbn [cells_size csize].
      apply DJP; left; clear - FBL ALO AL; lia. }
    assert (OBAQ : bytes_at psegs mQ (A2 + 16) bs).
    { eapply bytes_at_transport; [exact OBA| exact MUQ|].
      apply DJP; clear - FB2 B2T OBL ALO; lia. }
    assert (C152Q : rw_cells psegs mQ (ac_s1 F + 152) [C8 (wz (ax_152 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mQ 19 ltac:(lia) AFQ).
    assert (C248Q : rw_cells psegs mQ (ac_s1 F + 248) [C8 (wz (ax_248 X))])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mQ 31 ltac:(lia) AFQ).
    (* ==== a4A_pend: the note's arguments ; [S1 + 248] := rc ; jal dsl_note ==== *)
    eapply (A_A04_walk.a4A_pend FR fcQ (ac_s1 F) (V_A F) (ac_fr F) Q RNG mQ pv pend pbits (wz rcv) (wz (ax_152 X))
              (wz (ax_248 X)));
      [ exact PDR | exact PBR | exact AMB | lia | lia | left; clear - FBL ALO ALS EFR; lia | exact MIQ | exact PCQ
      | exact BCQ | exact C152Q | exact C248Q
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    intros mR MUR WMR MIR C248R.
    (* ---- r2: the frame store [S1 + 248] := rc: the frame at ascr_set248, the invariant closed again ---- *)
    assert (DJR : forall A0 n0, (A0 + n0 <= ac_s1 F + 248 \/ ac_s1 F + 256 <= A0) ->
                  disjoint_from [(ac_s1 F + 248, ac_s1 F + 256)] A0 n0).
    { intros A0 n0 H1. cbn [disjoint_from]. split; [exact H1| exact I]. }
    assert (AFR : aframeA F T (AFrameWA.ascr_set248 X rcv) hv sn st h2 fsv mR)
      by exact (AFrameWA.aframe_set248A F T X hv sn st h2 fsv mQ mR rcv AFQ MUR WMR C248R).
    assert (STR : stk psegs mR (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T (AFrameWA.ascr_set248 X rcv) hv sn st h2 fsv [(ac_s1 F + 248, ac_s1 F + 256)]
               mQ mR FSV EFR0 ltac:(lia) STQF MUR WMR); [| exact AFR].
      apply DJR. clear - ALS EFR. lia. }
    assert (VR : VAT psegs mR (V_A F) c).
    { unfold VAT in VQ |- *. eapply rw_cells_transport; [exact VQ| exact MUR| exact WMR|]. rewrite vcells_size.
      apply DJR; unfold V_A, A_V_OFF, VSIZE; clear - FBL ALO ALS EFR; lia. }
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s mQ c) MCQ) as (LAQ & LBLQ & errvQ & MOQ).
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d s mQ mR [(ac_s1 F + 248, ac_s1 F + 256)] c c
                LAQ LBLQ errvQ MOQ AOK MUR WMR) as (MCR & PQR).
    { apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    { constructor; [right; cbn [fst snd]; lia| constructor]. }
    { exact MIR. }
    { exact STR. }
    { exact VR. }
    { exact REL. }
    { exact WF. }
    { exact (ArmKit25A.dkeepA_refl d). }
    { reflexivity. }
    { reflexivity. }
    assert (PRR : presFA AI F (winArmA F) m mR).
    { eapply (ASpPres.presFA_trans AI F); [exact PRQ|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PQR|].
      intros a Ha. unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *. lia. }
    assert (MUW : munch [(ac_fr F + 128, ac_fr F + 132); (ac_fr F + 144, ac_fr F + 148); (ac_lo F + 4096, ac_s1 F);
                         (ac_s1 F + 248, ac_s1 F + 256)] m mR).
    { subst WP. eapply munch_trans.
      - eapply munch_weaken; [| exact MUQ]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & H2 & H3 & H4 & H5). exact (conj H1 (conj H2 (conj H3 H5))).
      - eapply munch_weaken; [| exact MUR]. intros x Hx. cbn [outside] in Hx |- *.
        destruct Hx as (H1 & H2 & H3 & H4 & H5). exact (conj H4 H5). }
    assert (FAR : forall A cs, rw_cells psegs mQ A cs ->
                  (A + Z.of_nat (cells_size cs) <= ac_s1 F + 248 \/ ac_s1 F + 256 <= A) -> rw_cells psegs mR A cs).
    { intros A cs H HA'. eapply rw_cells_transport; [exact H| exact MUR| exact WMR|]. apply DJR. exact HA'. }
    pose proof (FAR _ _ PCQ ltac:(left; cbn [cells_size csize]; clear - FBL ALO ALS EFR; lia)) as PCR.
    pose proof (FAR _ _ BCQ ltac:(left; cbn [cells_size csize]; clear - FBL ALO ALS EFR; lia)) as BCR.
    pose proof (FAR _ _ C0Q ltac:(left; cbn [cells_size csize]; clear - FBI BIT Epv Hni ALO ALS EFR; lia)) as C0R.
    pose proof (FAR _ _ C24Q ltac:(left; cbn [cells_size csize]; clear - FBI BIT Epv Hni ALO ALS EFR; lia)) as C24R.
    pose proof (FAR _ _ SOQ ltac:(left; cbn [cells_size csize]; clear - FBL ALO AL ALS EFR; lia)) as SOR.
    assert (BAR : bytes_at psegs mR (A2 + 16) bs).
    { eapply bytes_at_transport; [exact OBAQ| exact MUR|]. apply DJR. left. clear - FB2 B2T OBL ALO ALS EFR; lia. }
    exact (K prc pend pbits mR fcQ t0q t1q t2q a7q t3q t4q t5q t6q eq_refl PDR PBR MCR FRMQ MIR PRR MUW
             (wmono_trans psegs _ _ _ WMQ WMR) PCR BCR AFR C0R C24R SOR BAR).
  Qed.

  (** a slice of a live heap block, any length (the empty one included), from a granule-aligned start: its shadow facts
      and footprint as dsl_report takes them (A4A's slice_any4) *)
  Lemma slice_anyT : forall L RNG st LB (m : mem) p A k P n,
    AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ rng RNG P n /\ rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia)) as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
    destruct (Z.eq_dec n 0) as [->|NZ].
    - destruct SZ8 as (r & SL & U).
      assert (N8 : nshz P 8 = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 8 - 1) / 8) with (P / 8) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      assert (N0 : nshz P 0 = 0%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - H8 P0; Z.div_mod_to_equations; lia).
        replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity. }
      unfold shz_bytes in U. rewrite N8 in U. cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0).
      { unfold shz_last_ok in SL. destruct SL as [SL|SL]; [exact SL| clear - SL H8 P0; Z.div_mod_to_equations; lia]. }
      subst r. split; [| split].
      + exists 0. split; [left; reflexivity|]. unfold shz_bytes. rewrite N0. cbn [Nat.pred repeat app]. exact U.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia)) as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.

  (** a heap block's bytes lie outside the note's write set (FHB for the fake region, AI_blocks_disjoint for V) *)
  Lemma heap_noteT : forall F2 RNG st LA LBL (m : mem) (p : aptrA) A k sp A0 n0,
    actx_siteA F2 -> AHEAPa (ac_L F2) RNG st (LBa F2 LA LBL) m -> In (p, A, k) (ac_lb F2 ++ LA ++ LBL) ->
    A <= A0 -> A0 + n0 <= A + k -> 0 <= n0 -> sp <= ac_sp F2 ->
    disjoint_from (A_nsiteS.noteWA F2 sp) A0 n0.
  Proof.
    intros F2 RNG st LA LBL m p A k sp A0 n0 AOK HP IN H1 H2 H3 SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof (blkA_range AI _ _ _ F2 LA LBL m (p, A, k) HP IN) as (BK & B1 & BT).
    unfold ab3_addr, ab3_size in BK, B1, BT. cbn [fst snd] in BK, B1, BT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK, FKR.
    pose proof (FHB _ _ _ _ _ p A k HP (In_LBa_l _ _ _ _ IN)) as HF.
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (In_LBa_l _ _ _ _ IN) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV.
    cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size
         fst snd] in DV.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_nsiteS.noteWA,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
    cbn [disjoint_from]. rewrite !shadow_of_div. unfold V_A, A_V_OFF, A_V_SIZE, SHB in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
    - left. lia.
    - destruct BK as [BK|BK]; [left| right]; clear - BK ALO AL AH SPS AAB AB47 H1 H2 H3; Z.div_mod_to_equations; lia.
    - destruct HF as [HF|HF]; [left| right]; lia.
    - destruct BK as [BK|BK]; [left| right]; clear - BK FKR AL AH H1 H2 H3; Z.div_mod_to_equations; lia.
    - clear - DV VSZ H1 H2 H3. lia.
    - right. clear - BK H1. lia.
    - right. clear - BK H1. lia.
  Qed.

  (** r2: from dsl_note's entry: the note (NSITE), the report of the output when there is some (REPORT: a4A_n's
      avail_out < cap branch), note_msg (NMSG: a4A_m / a4A_mr), the cursors cleared (a4A_x), pend / bits poisoned
      again (a4A_p0): up to the shared tail's clamp A4_EXIT with s2 = s, s3 = the cap, s4 = the op index (the frame's
      word 424, read back by a4A_x), s5 = s + 24's shadow address, s6 = the shadow base (word 456), s7 = the fake
      frame's shadow address, s8 = rc_ok, s10 = V. The sites run at F itself with sp = ac_s1 F. The frame is the
      contract's aframeA: a4A_n reads its scratch words 160 / 168 / 176 (as a4A_r4a / a4A_b left them) and 248 (rc,
      as pend4A left it), a4A_x the words 248 / 424 / 456; never written here *)
  Lemma fin4A : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (RNG : footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv rcv lvl strat pend pbits DO oc : Z)
      (out : list Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (P : Z * DS -> PStateA -> footprint -> machine_state -> Prop) (x5 x6 x7 x8 x17 x25 x27 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG ->
    MemInvAc LIB hp AI glob_shzA F RNG d s m c -> dinv d -> frm0 fc ->
    d_pc d <= d_fe d -> d_out_bytes d + 3 * 239 < 2^63 ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    -2^31 <= lvl < 2^31 -> -2^31 <= strat < 2^31 -> -2^31 <= rcv < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m ->
    ax_160 X = Z.shiftr (pv + 24) 3 + SHB -> ax_168 X = pv + 24 -> ax_176 X = pv + 32 -> ax_248 X = rcv ->
    rw_cells psegs m (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m pv [C8 (wz 0); C4 (wz 0)] ->
    rw_cells psegs m (pv + 24) [C8 (wz (DO + Z.of_nat (length out))); C4 (wz (oc - Z.of_nat (length out)))] ->
    rw_cells psegs m AddrA.d_sc_out [C8 (wz DO)] -> 0 <= DO < 2^64 ->
    bytes_at psegs m DO (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> Z.of_nat (length out) <= oc ->
    0 <= oc <= 16384 ->
    (forall (RNG' : footprint) (d' : DS) (s' : PStateA) (m' : mem) (c' : vmc) (FR' : bvmap 5 word) (fc' : bv 32)
            (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
       MemInvAc LIB hp AI glob_shzA F RNG' d' s' m' c' -> dinv d' -> mf 3 d d' -> frm0 fc' ->
       presFA AI F (winArmA F) m m' ->
       aframeA F T X hv sn st h2 fsv m' ->
       (forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                   \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                  a <> shadow_of (ac_fr F) + 16 -> a <> shadow_of (ac_fr F) + 18 -> m' (Mem.wa a) = m (Mem.wa a)) ->
       rw_cells psegs m' (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 (-8))] ->
       rw_cells psegs m' (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegs RNG' (P (rc_okZ rcv, d') s' RNG')
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 (wz (ac_s1 F))
                  (wz (-8)) y11 y12 y13 y14 y15 y16 y17 (wz pv) (wz oc) (wz (ax_424 X)) (wz (Z.shiftr (pv + 24) 3 + SHB))
                  (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz (rc_okZ rcv)) x25 (wz (V_A F)) x27 y28 y29 y30 y31)
             FR' (wz A_A04_walk.A4_EXIT) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG
      (fun ms' => implMDA RNG (tail_m4T (A_A04_line.params_line lvl strat rcv pend pbits) rcv out z d) s P ms')
      (MS (mkR (wz A_A04_walk.A4_RET_NOTE) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8
               (wz (ac_s1 F)) (wz (V_A F)) (wz A_A04_walk.A_FMT_def_paramsA) (wz lvl) (wz strat) (wz rcv)
               (wz (ASegKitA.lw32A pend)) (wz pbits) x17 (wz pv) (wz oc) (wz rcv) (wz (Z.shiftr (pv + 32) 3 + SHB))
               (wz (ac_fr F + 144)) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz (ac_fr F + 128)) x25 (wz (V_A F)) x27
               x28 x29 x30 x31)
          FR (wz AddrA.f_dsl_note) fc None m (seg_rom psegs)).
  Proof using GS_ACI ACI_FILE ACI_BUF NSITE REFILE REPORT NMSG FHB ZERRA.
    intros F FR fc RNG d s m c slot z ds hn pv rcv lvl strat pend pbits DO oc out T X hv sn st h2 fsv P
           x5 x6 x7 x8 x17 x25 x27 x28 x29 x30 x31 AOK EFR FP MC DI FC PCF OB SLT NTH PWS LVR STR RCR PDR PBR
           FSV AF E160 E168 E176 E248 S16 S18 C0 C24 SO DOR OBA OBY OLEN OCR K.
    unfold A_TRF_SIZE in EFR.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    assert (S1R : 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47) by lia.
    pose proof VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FBK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) by (clear - FBK VSZ AL; lia).
    assert (AMB : amem_rng (ac_fr F) 512).
    { unfold amem_rng, SHB, HIGHMEM_LO. clear - FBK VSZ AH. destruct FBK as [B1|B1]; [left| right]; lia. }
    assert (SHE : shadow_of (ac_fr F) = ac_fr F / 8 + 2147450880) by (rewrite shadow_of_div; reflexivity).
    assert (SHR : 2147450880 <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= 17594333495296
                  /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SHE; clear - FBL AL AH ALO; Z.div_mod_to_equations; lia).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    set (line := A_A04_line.params_line lvl strat rcv pend pbits) in *.
    pose proof (A_A04_line.params_line_len lvl strat rcv pend pbits) as LL. fold line in LL.
    (* ---- the stream's block and sc_out's block at m: apart from the note's writes ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _).
    fold (LBa F LA LBL) in HP.
    destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWS)
      as (HA & ps & As & ks & LX & SREP & INs & EPV & BSZ & ABR & R1 & R2 & SH).
    assert (INs' : In (ps, As, ks) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact INs).
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _ & SCO & _).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2K.
    assert (EDO : DO = A2 + 16).
    { pose proof (C8_detT m _ _ _ SO (proj1 SCO)) as E. apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by lia. exact E. }
    subst DO.
    (* the note's write set (as the report's and note_msg's, at the same sp) misses the stream, sc_out's bytes and its
       pointer cell: pure arithmetic, proved once at m *)
    assert (DN : forall A0 n0, pv <= A0 -> A0 + n0 <= pv + 112 -> 0 <= n0 ->
                 disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) A0 n0)
      by (intros A0 n0 X1 X2 X3; apply (heap_noteT F RNG (psa_m s) LA LBL m ps As ks (ac_s1 F) A0 n0 AOKs HP INs'); lia).
    assert (DD : forall A0 n0, A2 + 16 <= A0 -> A0 + n0 <= A2 + 16400 -> 0 <= n0 ->
                 disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) A0 n0)
      by (intros A0 n0 X1 X2 X3; apply (heap_noteT F RNG (psa_m s) LA LBL m p2 A2 16400 (ac_s1 F) A0 n0 AOKs HP IN2); lia).
    assert (DSO : disjoint_from (A_nsiteS.noteWA F (ac_s1 F)) AddrA.d_sc_out 8).
    { pose proof FKR as FKR'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKR'.
      unfold A_nsiteS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ. cbn [disjoint_from].
      rewrite !shadow_of_div. unfold SHB. clear - FKR' VIM ALO AL ALS EFR.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))); try (left; lia); try (right; lia);
        left; Z.div_mod_to_equations; lia. }
    pose proof (ArmKit25A.vnote_d_mf true line d ltac:(lia) PCF) as MFN.
    pose proof (ArmKit25A.vnote_d_dinv true line d ltac:(lia) ltac:(lia) DI) as DIN.
    (* ==== dsl_note(V, "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n", ..) (NSITE) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta. unfold tail_m4T.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG d s m c OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_params_lvl line
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i lvl;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i strat;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_u pend;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i pbits]
                A_A04_walk.A_FMT_def_paramsA (ac_s1 F) []);
        [ exact AOKs | exact FP | exact MC | exact SMF0 | exact SMF3
        | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; cbn [length Z.of_nat]; lia
        | clear - A32 EFR; Z.div_mod_to_equations; lia
        | cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; lia
        | vm_compute; reflexivity
        | cbn [A_nsiteS.args_staticA app];
          split; [apply arg_iT; lia|]; split; [apply arg_iT; lia|]; split; [apply arg_iT; lia|];
          split; [apply arg_lwT; lia|]; split; [apply arg_iT; lia| exact I]
        | apply A_A04_line.params_line_renders; lia
        | vm_compute; reflexivity
        | apply A_A04_line.params_line_len
        | apply A_A04_line.params_line_bytes
        | lia
        | exact FC ]. }
    cbv beta. intros [uN dN] sN RNGN msN [FPLEN NPN].
    destruct NPN as (qn0 & qn1 & qn2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & qn3 & qn4 & qn5 & qn6 & FRN & fcN & mN
                     & -> & FRMN & EDN & MCN & PRN & MUN & WMN & KPN).
    cbn [snd] in EDN, MCN |- *. subst dN.
    set (dN := A_nsiteS.vnote_dA true line d) in *.
    match type of MCN with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (cN := cc) in * end.
    assert (EHN : d_h dN = d_h d) by exact (proj1 (proj2 (ArmKitM2A.vnote_d_same true line d))).
    assert (PWSN : nthN slot (pws cN) 0 = pv) by exact PWS.
    assert (PCN : d_pc dN <= d_fe dN /\ d_out_bytes dN + 2 * 239 < 2^63).
    { destruct (ArmKitM1A.vnote_d_pcfe true line d) as (X1 & X2 & X3). change dN with (vnote_d true line d).
      rewrite X1, X2, X3. clear - PCF OB LL. lia. }
    assert (FPN : fpA F RNGN)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNGN RNG _ _ m AOKs HP FPLEN FP).
    pose proof FPN as (FSTKN & _ & FIMGN & _).
    (* ---- at mN: the locals' shadow bytes (the note keeps the callers' frames), the frame (at or above sp), the
            cursors, sc_out's pointer and bytes (outside the note's write set) ---- *)
    assert (KXN : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                             \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                   mN (Mem.wa a) = m (Mem.wa a))
      by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m mN a AOKs PRN Ha)).
    assert (S16N : rw_cells psegs mN (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact S16|]. intros a Ha. apply KXN. right. cbn in Ha.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
    assert (S18N : rw_cells psegs mN (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact S18|]. intros a Ha. apply KXN. right. cbn in Ha.
      unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
    assert (AFN : aframeA F T X hv sn st h2 fsv mN).
    { unfold aframeA in AF |- *. eapply A_hsiteA.rw_cells_agreeA; [exact AF|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPN. clear - Ha AAB AB47 EFR ALO ALS AL. lia. }
    assert (C24N : rw_cells psegs mN (pv + 24) [C8 (wz (A2 + 16 + Z.of_nat (length out)));
                                               C4 (wz (oc - Z.of_nat (length out)))]).
    { eapply rw_cells_transport; [exact C24| exact MUN| exact WMN|]. cbn [cells_size csize]. apply DN; lia. }
    assert (SON : rw_cells psegs mN AddrA.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SO| exact MUN| exact WMN|]. exact DSO. }
    assert (OBAN : bytes_at psegs mN (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OBA| exact MUN|]. unfold to_bytes; rewrite length_map. apply DD; lia. }
    (* ---- static facts: the stream's struct and the frame (a4A_n / a4A_x's zsblkS) ---- *)
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BK.
    assert (ZB : ASegKitA.zsblkS (ac_s1 F) pv).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      clear - EPV BSZ BK BT AL AH ALO ALS AAB AB47 EFR. Z.div_mod_to_equations. lia. }
    (* ==== the shared continuation from note_msg's call: note_msg (NMSG), a4A_x (the cursors cleared), a4A_p0 (pend /
       bits poisoned), K ==== *)
    assert (NMK : forall (RNGX : footprint) (dX : DS) (sX : PStateA) (mX : mem) (cX : vmc) (FRX : bvmap 5 word)
                         (fcX : bv 32) (k : Z) (w5 w6 w7 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 : word),
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGX -> fpA F RNGX ->
              MemInvAc LIB hp AI glob_shzA F RNGX dX sX mX cX -> dinv dX -> mf k d dX -> 0 <= k <= 2 -> frm0 fcX ->
              presFA AI F (winVA F) m mX -> d_h dX = d_h d -> nthN slot (pws cX) 0 = pv ->
              d_out_bytes dX + 239 < 2^63 -> d_pc dX <= d_fe dX ->
              aframeA F T X hv sn st h2 fsv mX ->
              rw_cells psegs mX (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)] ->
              rw_cells psegs mX (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)] ->
              implMDA RNGX (bindD (ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z)
                              (fun _ => DslPrimD.ret (rc_okZ rcv)) dX) sX P
                (MS (mkR (wz A_A04_walk.A4_RET_MSG) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) w5 w6 w7
                         x8 (wz (ac_s1 F)) (wz (V_A F)) (wz pv) w12 w13 w14 w15 w16 w17 (wz pv)
                         (wz oc) (wz (pv + 24)) (wz (Z.shiftr (pv + 24) 3 + SHB)) (wz (pv + 32))
                         (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz (Z.shiftr (pv + 32) 3 + SHB)) x25 (wz (V_A F)) x27
                         w28 w29 w30 w31)
                    FRX (wz AddrA.f_note_msg) fcX None mX (seg_rom psegs))).
    { intros RNGX dX sX mX cX FRX fcX k w5 w6 w7 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 FPX FPAX MCX DIX MFX KR FCX PRX
             EHX PWSX OBX PCX AFX S16X S18X.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGX dX sX mX cX) MCX) as (LAX & LBLX & errvX & MOX).
      pose proof MOX as (_ & _ & _ & _ & _ & HPX & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIX & STKX & _ & _ & _ & _ & _
                         & GLOBX & _ & _).
      fold (LBa F LAX LBLX) in HPX.
      assert (NTHX : nthN slot (d_h dX) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
        by (rewrite EHX; exact NTH).
      destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNGX dX sX mX cX LAX LBLX errvX slot z ds hn pv MOX SLT NTHX PWSX)
        as (HAX & psX & AsX & ksX & LXX & SREPX & INsX & EPVX & BSZX & ABRX & R1X & R2X & SHX).
      pose proof ABRX as (BKX & K0X & BTX & A16X).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKX.
      (* ---- s->msg's cell, its shadow byte and footprint; the model's msg as note_msg's site reads it ---- *)
      destruct (srep_msgT mX _ _ pv z ds SREPX) as (ma & ZM & C48X).
      rewrite (wz_modT ma) in C48X.
      assert (S48 : u8ro psegs mX (shadow_of (pv + 48)) [Z_to_bv 8 0]).
      { replace (shadow_of (pv + 48)) with (Z.shiftr (AsX + 64) 3 + SHB)
          by (rewrite shadow_of_div, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; rewrite EPVX;
              replace (AsX + 16 + 48) with (AsX + 64) by lia; reflexivity).
        exact (A_A04_cur.blk_shz_field4 mX AsX ksX 64 SHX A16X ltac:(clear - BKX BTX AH; lia) ltac:(clear - BKX BTX AH; lia) ltac:(lia)
                 ltac:(clear - BSZX; Z.div_mod_to_equations; lia)). }
      assert (RQ48 : rng RNGX (pv + 48) 8) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1X| clear - EPVX BSZX; lia| clear - EPVX BSZX; lia]).
      assert (RS48 : rng RNGX (shadow_of (pv + 48)) 1).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2X| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
          clear - EPVX BSZX A16X K0X BKX; Z.div_mod_to_equations; lia. }
      assert (MSGN : zs_msg z = MSG_NULL -> ma mod 2^64 = 0).
      { intros EN. destruct ZM as [[_ E0]|(err & EE & ER & _)]; [rewrite E0; reflexivity|].
        exfalso. rewrite EN in EE. revert EE. unfold MSG_NULL, MSG_ERR.
        assert (B : ((err <? -6) || (2 <? err))%bool = false) by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
        rewrite B. lia. }
      assert (MSGT : zs_msg z <> MSG_NULL -> 0 < ma mod 2^64
                     /\ A_notemsgS.msg_strA mX (ma mod 2^64) (ZApiMisc.zmsg (zs_msg z))).
      { intros NN. destruct ZM as [[EN _]|(err & EE & ER & CL)]; [exfalso; exact (NN EN)|].
        rewrite EE. exact (ZERRA mX err ma MIX GLOBX ER CL). }
      (* ==== note_msg(V, s) (NMSG) ==== *)
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NMSG F RNGX dX sX mX cX LAX LBLX errvX z pv (ma mod 2^64) (ac_s1 F)).
        1: exact AOKs. 1: exact FPAX. 1: exact MOX. 1: exact SMF0. 1: exact SMF3.
        1: unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia.
        1: lia.
        1: clear - A32 EFR; Z.div_mod_to_equations; lia.
        1: exact C48X. 1: clear - EPVX A16X; Z.div_mod_to_equations; lia. 1: lia.
        1: left; lia. 1: lia.
        1: exact S48. 1: exact RQ48. 1: exact RS48. 1: exact MSGN. 1: exact MSGT. 1: exact OBX. 1: exact FCX. }
      cbv beta. intros [uY dY] sY RNGY msY [FPLEY NPY].
      unfold A_nsiteSo.note_postAo in NPY.
      destruct NPY as (k0 & k1 & k2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & k3 & k4 & k5 & k6 & FRY & fcY & mY & -> & FRMY
                       & EdY & MOY & PRY & MUY & WMY & KPY).
      cbn [snd] in EdY, MOY |- *. subst dY. cbv beta.
      set (lZ := A_notemsgS.nm_lineA z) in *.
      set (dY := A_nsiteS.vnote_dA true lZ dX) in *.
      match type of MOY with MemInvAo _ _ _ _ _ _ _ _ _ ?cc _ _ _ => set (cY := cc) in * end.
      pose proof (nm_line_lenT z) as LLZ. fold lZ in LLZ.
      pose proof (ArmKit25A.vnote_d_dinv true lZ dX LLZ OBX DIX) as DIY.
      assert (MFY : mf 3 d dY).
      { eapply ArmKit25A.mf_mono;
          [eapply ArmKit25A.mf_trans; [exact MFX| exact (ArmKit25A.vnote_d_mf true lZ dX LLZ PCX)| lia| lia]| lia]. }
      assert (EHY : d_h dY = d_h d) by (rewrite <- EHX; exact (proj1 (proj2 (ArmKitM2A.vnote_d_same true lZ dX)))).
      assert (NTHY : nthN slot (d_h dY) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
        by (rewrite EHY; exact NTH).
      assert (PWSY : nthN slot (pws cY) 0 = pv) by exact PWSX.
      pose proof MOY as (_ & _ & _ & _ & _ & HPY & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIY & STKY & _).
      fold (LBa F LAX LBLX) in HPY.
      assert (FPLEXY : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGY)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPX| exact FPLEY]).
      assert (FPAY : fpA F RNGY)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNGX RNGY RNG _ _ m AOKs HP FPLEY FPAX).
      pose proof FPAY as (FSTKY & _ & _ & _ & _ & _ & _ & _ & FFRSY).
      destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNGY dY sY mY cY LAX LBLX errvX slot z ds hn pv MOY SLT NTHY PWSY)
        as (HAY & psY & AsY & ksY & LXY & SREPY & INsY & EPVY & BSZY & ABRY & R1Y & R2Y & SHY).
      pose proof ABRY as (BKY & K0Y & BTY & A16Y).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKY.
      assert (FBIY : AsY + ksY <= ac_fr F \/ ac_fr F + 1128 <= AsY).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPY
                      (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INsY)))))
                      (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in D. cbn [fst snd] in D. clear - D VSZ. lia. }
      destruct (ZdRepLawsA.srep_defA_cur _ _ _ _ _ _ SREPY) as (ni & ai & no & ao & CN & CA & CO & CAO).
      assert (C24Y : rw_cells psegs mY (pv + 24) [C8 no; C4 ao]).
      { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mY (pv + 24) [C8 no] [C4 ao])).
        split; [exact CO|]. replace (pv + 24 + Z.of_nat (cells_size [C8 no])) with (pv + 32) by (cbn; lia). exact CAO. }
      assert (SH24Y : u8ro psegs mY (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0]).
      { rewrite EPVY. replace (AsY + 16 + 24) with (AsY + 40) by lia.
        exact (A_A04_cur.blk_shz_field4 mY AsY ksY 40 SHY A16Y ltac:(clear - BKY BTY AH; lia) ltac:(clear - BKY BTY AH; lia) ltac:(lia)
                 ltac:(clear - BSZY; Z.div_mod_to_equations; lia)). }
      assert (SH32Y : u8ro psegs mY (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]).
      { rewrite EPVY. replace (AsY + 16 + 32) with (AsY + 48) by lia.
        exact (A_A04_cur.blk_shz_field4 mY AsY ksY 48 SHY A16Y ltac:(clear - BKY BTY AH; lia) ltac:(clear - BKY BTY AH; lia) ltac:(lia)
                 ltac:(clear - BSZY; Z.div_mod_to_equations; lia)). }
      assert (RPY : rng RNGY pv 40) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1Y| clear - EPVY BSZY; lia| clear - EPVY BSZY; lia]).
      assert (RPSY : rng RNGY (Z.shiftr pv 3 + SHB) 14).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2Y| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - EPVY BSZY A16Y K0Y BKY; Z.div_mod_to_equations; lia. }
      (* ---- at mY: the frame (at or above sp), the locals' shadow bytes ---- *)
      assert (AFY : aframeA F T X hv sn st h2 fsv mY).
      { unfold aframeA in AFX |- *. eapply A_hsiteA.rw_cells_agreeA; [exact AFX|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPY. clear - Ha AAB AB47 EFR ALO ALS AL. lia. }
      assert (C248Y : rw_cells psegs mY (ac_s1 F + 248) [C8 (wz rcv)])
        by (rewrite <- E248; exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mY 31 ltac:(lia) AFY)).
      assert (C424Y : rw_cells psegs mY (ac_s1 F + 424) [C8 (wz (ax_424 X))])
        by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mY 53 ltac:(lia) AFY).
      assert (C456Y : rw_cells psegs mY (ac_s1 F + 456) [C8 (wz SHB)])
        by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mY 57 ltac:(lia) AFY).
      assert (KXX : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                               \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                     mX (Mem.wa a) = m (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F m mX a AOKs PRX Ha)).
      assert (KXY : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                               \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                     mY (Mem.wa a) = mX (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F mX mY a AOKs PRY Ha)).
      assert (S16Y : rw_cells psegs mY (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S16X|]. intros a Ha. apply KXY. right. cbn in Ha.
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (S18Y : rw_cells psegs mY (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S18X|]. intros a Ha. apply KXY. right. cbn in Ha.
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      (* ==== ret (rc_okZ rc): a4A_x (next_out / avail_out cleared ; s6 = (rc != 0)), a4A_p0, the clamp entry ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A04_walk.a4A_x FRY fcY (ac_s1 F) (V_A F) (ac_fr F) _ RNGY mY pv rcv no ao (wz (ax_424 X))).
      1: exact ZB. 1: exact (proj1 S1R). 1: exact (proj2 S1R). 1: exact RCR. 1: exact MIY. 1: exact C248Y.
      1: exact C424Y. 1: exact C456Y. 1: exact C24Y. 1: exact SH24Y. 1: exact SH32Y. 1: exact RPY. 1: exact RPSY.
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
           [exact FSTKY| clear - ALS EFR TOP AAB AB47 ALO; lia| clear - ALS EFR TOP AAB AB47 ALO; lia].
      1: eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
           [exact FSTKY| clear - ALS EFR TOP AAB AB47 ALO; lia| clear - ALS EFR TOP AAB AB47 ALO; lia].
      intros mZ MUZ WMZ MIZ C24Z y10.
      assert (CNZ : rw_cells psegs mZ (pv + 0) [C8 ni]).
      { eapply rw_cells_transport; [exact CN| exact MUZ| exact WMZ|]. cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
      assert (CAZ : rw_cells psegs mZ (pv + 8) [C4 ai]).
      { eapply rw_cells_transport; [exact CA| exact MUZ| exact WMZ|]. cbn [disjoint_from cells_size csize]. split; [lia| exact I]. }
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mZ (pv + 24) [C8 (wz 0)]
                           [C4 (wz 0)]) C24Z) as [COZ CAOZ].
      replace (pv + 24 + Z.of_nat (cells_size [C8 (wz 0)])) with (pv + 32) in CAOZ by (cbn; lia).
      assert (STKZ : stk psegs mZ (ac_lo F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STKY| exact MUZ| exact WMZ|]. cbn [disjoint_from]. split; [| exact I].
        right. clear - EPVY BSZY BTY ALO. lia. }
      destruct (A_A04_cur.cur_closeA AI glob_shzA REFILE F RNGY dY sY mY mZ cY LAX LBLX errvX slot z ds hn pv (ac_sp F)
                  [(pv + 24, pv + 36)] AOKs MOY DIY SLT NTHY PWSY) as (MCZ & PRZ);
        [ lia | lia
        | exact MUZ | exact WMZ | exact MIZ
        | constructor; [cbn [fst snd]; split; [lia| left; intros a Ha; unfold cur_ivlA; lia]| constructor]
        | exists ni, ai, (wz 0), (wz 0); unfold zs_curwA; split; [exact CNZ|]; split; [exact CAZ|];
          split; [exact COZ| exact CAOZ]
        | exact STKZ | ].
      assert (DZ : forall A0 n0, (A0 + n0 <= AsY \/ AsY + ksY <= A0) -> disjoint_from [(pv + 24, pv + 36)] A0 n0)
        by (intros A0 n0 H; cbn [disjoint_from]; split; [clear - H EPVY BSZY; lia| exact I]).
      assert (S16Z : rw_cells psegs mZ (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
      { eapply rw_cells_transport; [exact S16Y| exact MUZ| exact WMZ|]. cbn [cells_size csize]. apply DZ.
        clear - SHR BKY. lia. }
      assert (S18Z : rw_cells psegs mZ (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
      { eapply rw_cells_transport; [exact S18Y| exact MUZ| exact WMZ|]. cbn [cells_size csize]. apply DZ.
        clear - SHR BKY. lia. }
      assert (AFZ : aframeA F T X hv sn st h2 fsv mZ).
      { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv [(pv + 24, pv + 36)] mY mZ FSV AFY MUZ WMZ). apply DZ.
        right. clear - BTY ALO ALS EFR. lia. }
      (* ==== a4A_p0: pend and bits poisoned again ; the clamp entry ==== *)
      eapply (A_A04_walk.a4A_p0 FRY fcY (ac_s1 F) (V_A F) (ac_fr F) _ RNGY mZ (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMB | exact MIZ | exact S16Z | exact S18Z
        | change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F));
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRSY| lia| lia] | ].
      intros mW MUW WMW MIW C16W C18W.
      change (Z.shiftr (ac_fr F) 3 + SHB) with (shadow_of (ac_fr F)) in MUW, C16W, C18W.
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGY dY sY mZ cY) MCZ) as (LAZ & LBLZ & errvZ & MOZ).
      set (WNX := [(shadow_of (ac_fr F) + 16, shadow_of (ac_fr F) + 17); (shadow_of (ac_fr F) + 18, shadow_of (ac_fr F) + 19)])
        in MUW.
      assert (LPW : A_inllwA.lw_piecesA F WNX).
      { subst WNX. unfold A_inllwA.lw_piecesA, A_FK_LSH_LO, A_FK_LSH_HI.
        constructor; [right; cbn [fst snd]; lia|]. constructor; [right; cbn [fst snd]; lia| constructor]. }
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNGY dY sY mZ mW cY
                  LAZ LBLZ errvZ WNX AOKs MOZ MUW WMW MIW LPW) as [MCW PRW].
      assert (AFW : aframeA F T X hv sn st h2 fsv mW).
      { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv WNX mZ mW FSV AFZ MUW WMW).
        apply (A_inllwA.lw_pieces_disjoint F WNX _ _ LPW); right;
          unfold V_A, A_V_OFF, A_FK_LSH_HI; clear - FBL SHR ALO ALS EFR; lia. }
      (* every other local byte and locals' shadow byte is as at m *)
      assert (KXL : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                               \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                     a <> shadow_of (ac_fr F) + 16 -> a <> shadow_of (ac_fr F) + 18 -> mW (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha N16 N18.
        assert (AR : 0 <= a < 2^64 /\ (a + 1 <= AsY \/ AsY + ksY <= a)).
        { unfold A_FK_LOC, V_A, A_V_OFF, A_FK_LSH_LO, A_FK_LSH_HI in Ha. clear - Ha FBL SHR AH FBIY BKY. lia. }
        rewrite (MUW (Mem.wa a))
          by (rewrite Mem.wa_unsigned by exact (proj1 AR); subst WNX; cbn [outside]; clear - N16 N18;
              repeat split; try exact I; lia).
        rewrite (MUZ (Mem.wa a))
          by (rewrite Mem.wa_unsigned by exact (proj1 AR); cbn [outside]; split; [| exact I];
              clear - AR EPVY BSZY; lia).
        rewrite (KXY a Ha). exact (KXX a Ha). }
      assert (PRF : presFA AI F (winArmA F) m mW).
      { eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRX| exact WVA]|].
        eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRY| exact WVA]|].
        eapply (ASpPres.presFA_trans AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRZ| exact WVA]| exact PRW]. }
      change (if rcv =? 0 then 0 else 1) with (rc_okZ rcv).
      eapply (K RNGY dY sY mW cY FRY fcY);
        [ exact FPLEXY | exact MCW | exact DIY | exact MFY | exact FRMY | exact PRF | exact AFW | exact KXL
        | exact C16W | exact C18W ]. }
    (* ==== a4A_n: avail_out >= cap -> MSG | dsl_report(V, "  out", rc, sc_out, cap - avail_out) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNGN dN sN mN cN) MCN) as (LAN & LBLN & errvN & MON).
    pose proof MON as (_ & _ & _ & _ & SCRN & HPN & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & _).
    fold (LBa F LAN LBLN) in HPN.
    assert (NTHN : nthN slot (d_h dN) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite EHN; exact NTH).
    destruct (A_A04_cur.slot_blk4A AI glob_shzA F RNGN dN sN mN cN LAN LBLN errvN slot z ds hn pv MON SLT NTHN PWSN)
      as (HAN & psN & AsN & ksN & LXN & SREPN & INsN & EPVN & BSZN & ABRN & R1N & R2N & SHN).
    pose proof ABRN as (BKN & K0N & BTN & A16N).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in BKN.
    assert (SH32N : u8ro psegs mN (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0]).
    { rewrite EPVN. replace (AsN + 16 + 32) with (AsN + 48) by lia.
      exact (A_A04_cur.blk_shz_field4 mN AsN ksN 48 SHN A16N ltac:(clear - BKN BTN AH; lia) ltac:(clear - BKN BTN AH; lia) ltac:(lia)
                 ltac:(clear - BSZN; Z.div_mod_to_equations; lia)). }
    assert (C160N : rw_cells psegs mN (ac_s1 F + 160) [C8 (wz (Z.shiftr (pv + 24) 3 + SHB))])
      by (rewrite <- E160; exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mN 20 ltac:(lia) AFN)).
    assert (C168N : rw_cells psegs mN (ac_s1 F + 168) [C8 (wz (pv + 24))])
      by (rewrite <- E168; exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mN 21 ltac:(lia) AFN)).
    assert (C176N : rw_cells psegs mN (ac_s1 F + 176) [C8 (wz (pv + 32))])
      by (rewrite <- E176; exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mN 22 ltac:(lia) AFN)).
    assert (C248N : rw_cells psegs mN (ac_s1 F + 248) [C8 (wz rcv)])
      by (rewrite <- E248; exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mN 31 ltac:(lia) AFN)).
    assert (C472N : rw_cells psegs mN (ac_s1 F + 472) [C8 (wz A_A04_walk.A4_P51C)])
      by exact (AFrameWA.aframe_wordA F T X hv sn st h2 fsv mN 59 ltac:(lia) AFN).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mN (pv + 24)
                         [C8 (wz (A2 + 16 + Z.of_nat (length out)))] [C4 (wz (oc - Z.of_nat (length out)))]) C24N)
      as [_ C32N].
    replace (pv + 24 + Z.of_nat (cells_size [C8 (wz (A2 + 16 + Z.of_nat (length out)))])) with (pv + 32) in C32N
      by (cbn; lia).
    assert (RPN : rng RNGN pv 40) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R1N| clear - EPVN BSZN; lia| clear - EPVN BSZN; lia]).
    assert (RPSN : rng RNGN (Z.shiftr pv 3 + SHB) 14).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact R2N| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - EPVN BSZN A16N K0N BKN; Z.div_mod_to_equations; lia. }
    eapply (A_A04_walk.a4A_n FRN fcN (ac_s1 F) (V_A F) (ac_fr F) _ RNGN mN pv (A2 + 16) oc
              (oc - Z.of_nat (length out)) (wz rcv));
      [ exact ZB | lia | lia | lia | lia | lia | exact C160N | exact C168N | exact C176N | exact C248N | exact C472N
      | exact SON | exact C32N | exact SH32N | exact RPN | exact RPSN
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKN| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKN| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKN| lia| lia]
      | exact FIMGN | intros GE | intros LT ].
    - (* ===== no output: no report ; note_msg ===== *)
      destruct out as [|b bs]; [| exfalso; cbn [length] in GE; lia].
      eapply (A_A04_walk.a4A_m FRN fcN (ac_s1 F) (V_A F) _ RNGN mN pv).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      apply (A_hsiteA.implMDA_run_bind RNGN _ (fun d0 => (tt, d0))); [intros s0; reflexivity|].
      cbv beta. cbn [fst snd].
      eapply (NMK RNGN dN sN mN cN FRN fcN 1);
        [ exact FPLEN | exact FPN | exact MCN | exact DIN | exact MFN | lia | exact FRMN | exact PRN
        | exact EHN | exact PWSN | lia | exact (proj1 PCN) | exact AFN | exact S16N | exact S18N ].
    - (* ===== output: dsl_report(V, "  out", rc, sc_out, |out|) ; note_msg ===== *)
      destruct out as [|b bs]; [exfalso; cbn [length] in LT; lia|].
      replace (oc - (oc - Z.of_nat (length (b :: bs)))) with (Z.of_nat (length (b :: bs))) by lia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta iota.
      (* sc_out's bytes at mN: their block in the reopened invariant, by its pointer cell *)
      pose proof SCRN as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1' & k2' & k3' & ELAN & _ & SCON & _).
      assert (IN2N : In (q2, B2, 16400) (ac_lb F ++ LAN ++ LBLN))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELAN; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LAN LBLN mN _ HPN IN2N) as (B2KN & _ & B2TN).
      unfold ab3_addr, ab3_size in B2KN, B2TN. cbn [fst snd] in B2KN, B2TN.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B2KN.
      assert (EB2 : B2 = A2).
      { pose proof (C8_detT mN _ _ _ SCON (proj1 SON)) as E. apply (f_equal bv_unsigned) in E.
        rewrite !unsigned_lit in E by lia. lia. }
      subst B2.
      pose proof (In_LBa_l F LAN LBLN _ IN2N) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ q2 A2 16400 HPN IN2B)
        as (_ & (_ & _ & _ & A216) & _).
      destruct (slice_anyT _ _ _ _ mN q2 A2 16400 (A2 + 16) (Z.of_nat (length (b :: bs))) HPN IN2B ltac:(lia)
                  ltac:(clear - A216; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (SZo & Ro & Ros).
      (* ==== dsl_report(V, "  out", rc, sc_out, |out|) (REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (REPORT F RNGN dN sN mN cN (DslBytes.s "  out"%string) (b :: bs) A_A04_walk.A_W_outA (A2 + 16) rcv
                  (ac_s1 F) (wz rcv));
          [ exact AOKs | exact FPN | exact MCN | exact SMF0 | exact SMF3
          | unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A; lia
          | lia
          | clear - A32 EFR; Z.div_mod_to_equations; lia
          | vm_compute; reflexivity
          | vm_compute; discriminate
          | exact RCR
          | rewrite unsigned_lit_wrap; apply A_copyTA.mod64_mod32CT
          | exact OBY
          | exact OBAN
          | exact SZo
          | lia
          | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; lia
          | left; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; lia
          | exact Ro
          | exact Ros
          | lia
          | exact FRMN ]. }
      cbv beta. intros [uR dR] sR RNGR msR [FPLER NPR].
      destruct NPR as (r0 & r1 & r2 & ra0 & ra1 & ra2 & ra3 & ra4 & ra5 & ra6 & ra7 & r3 & r4 & r5 & r6 & FRR & fcR & mR & -> & FRMR
                       & EDR & MCR & PRR & MUR & WMR & KPR).
      cbn [snd] in EDR, MCR |- *. subst dR. cbv beta.
      set (lR := report_line (DslBytes.s "  out"%string) rcv (b :: bs)) in *.
      set (dR := A_nsiteS.vnote_dA true lR dN) in *.
      match type of MCR with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (cR := cc) in * end.
      pose proof (A_rsiteA.rpt_line_length (DslBytes.s "  out"%string) rcv (b :: bs) ltac:(vm_compute; discriminate)) as LLR.
      fold lR in LLR.
      (* the report line's length, in the one zlength the meter lemmas read *)
      assert (LLR' : zlength lR <= 239)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *; lia).
      pose proof (ArmKit25A.vnote_d_dinv true lR dN LLR' ltac:(lia) DIN) as DIR.
      assert (PCR : d_pc dR <= d_fe dR /\ d_out_bytes dR + 239 < 2^63).
      { destruct (ArmKitM1A.vnote_d_pcfe true lR dN) as (X1 & X2 & X3). change dR with (vnote_d true lR dN).
        rewrite X1, X2, X3. destruct PCN as [PC1 PC2]. split; [exact PC1|].
        (* zlength's element type differs (DslBytes.byte / Z): unfold both for lia *)
        clear - PC2 LLR'.
        cbv beta delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength DslBytes.byte] in *.
        lia. }
      assert (MFR : mf 2 d dR).
      { replace 2 with (1 + 1) by reflexivity.
        eapply ArmKit25A.mf_trans; [exact MFN| exact (ArmKit25A.vnote_d_mf true lR dN LLR' (proj1 PCN))| lia| lia]. }
      assert (EHR : d_h dR = d_h d) by (rewrite <- EHN; exact (proj1 (proj2 (ArmKitM2A.vnote_d_same true lR dN)))).
      assert (FPLENR : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGR)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLEN| exact FPLER]).
      assert (FPR : fpA F RNGR)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNGN RNGR RNG _ _ m AOKs HP FPLER FPN).
      assert (KXR : forall a, (ac_fr F + A_FK_LOC <= a < V_A F
                               \/ shadow_of (ac_fr F) + A_FK_LSH_LO <= a < shadow_of (ac_fr F) + A_FK_LSH_HI) ->
                     mR (Mem.wa a) = mN (Mem.wa a))
        by (intros a Ha; exact (A_inllwA.loc_keepVA AI F mN mR a AOKs PRR Ha)).
      assert (S16R : rw_cells psegs mR (shadow_of (ac_fr F) + 16) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S16N|]. intros a Ha. apply KXR. right. cbn in Ha.
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (S18R : rw_cells psegs mR (shadow_of (ac_fr F) + 18) [C1 (Z_to_bv 8 4)]).
      { eapply A_hsiteA.rw_cells_agreeA; [exact S18N|]. intros a Ha. apply KXR. right. cbn in Ha.
        unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (AFR : aframeA F T X hv sn st h2 fsv mR).
      { unfold aframeA in AFN |- *. eapply A_hsiteA.rw_cells_agreeA; [exact AFN|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV) in Ha. apply KPR. clear - Ha AAB AB47 EFR ALO ALS AL. lia. }
      (* ==== a4A_mr: note_msg(V, s) ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A04_walk.a4A_mr FRR fcR (ac_s1 F) (V_A F) (ac_fr F) _ RNGR mR pv).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply (NMK RNGR dR sR mR cR FRR fcR 2);
        [ exact FPLENR | exact FPR | exact MCR | exact DIR
        | exact MFR | lia | exact FRMR
        | eapply (A_hsiteA.presFA_transA AI F); [exact PRN| exact PRR]
        | exact EHR | exact PWSN | exact (proj2 PCR) | exact (proj1 PCR) | exact AFR | exact S16R | exact S18R ].
  Qed.
End Tl4A.
