(*          (               )            (row AU_A04,                              ; helper of the row holder             by
   the     's routing        and            's assignment       ; the piece split with                   ): D17b/DUAU/Tr2/Pf/
   AU_A04_tl.v = ARM 4's THREE SITE CALLS on the r2 ASan+UBSan (AU) image, at the instance LIBA / HPA and at the arm's own
   context F (AU: no dsl_step frame), in the form of          's AU_A25_proof NOTE25 (implMDA of the model call; post = fpk
   /\ the site's note post):
   - [note4A]   dsl_note(V, fmt, lvl, st, rc, pend, bits) for ZArmsGen.op_def_params_r2's line (l.944-945), the format
                AddrAU.d___str__45 (PenvA's row ZF_def_params_lvl); a5 / a6 the sign-extended 32-bit pend / bits;
   - [report4A] dsl_report(V, "  out", rc, sc_out, n) for a non-empty output in the sc_out buffer (scratch_okA's block
                (p2, A2, 16400), the bytes at A2 + 16), the label AddrAU.d___str__40 (PenvA's row ZW_out);
   - [msg4A]    note_msg(V, s) at a K_DEF slot's stream (s->msg's cell from the stream's representation, its shadow
                byte and footprint from the stream's heap block, the msg's text from z_errmsg: A_errmsgbA.errmsgb_A and
                the law ERRL).
   Section hypotheses (all placed statements;     list to                   ): NSITE (Sites.note_siteA_r2), RSITE
   (Sites.report_siteGP_r2), NMSG (Sp.A_notemsgS), ERRL (Sp.ErrMsgsA.errmsgs_lawA; the composition closes it by
   Sp.ErrMsgsTopA.errmsgs_topA).
       image-free restatements (Local helpers; same words as the published sources): the line [params_line] and its
   three facts (         's ASan Pf/A_A04_line         , over DU/Sp/A4_line.zline_def_params); [srep_msg4] (         's
   A_A04_tl.srep_msgT), [slot_blk4] (A_A04_cur.slot_blk4A), [blk_shz_field4] (A_A04_cur's), [slice_any4]
   (A_A04_tl.slice_anyT), [C8_det4] (A_A04_tl.C8_detT), at the AU vocabulary.
   [AU4_FMT_eq] / [AU4_OUT_eq]: the walk's auipc forms of the two strings ARE the AddrAU names (computed).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A4_line.   (* zline_def_params (image-free, placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA A_refileA A_ksiteA A_notemsgS A_nsiteSo ErrMsgsA A_errmsgbA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rngF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module RS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Module PLZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.

(* the image's end as its value, for lia (the text names it; the number is computed) *)
Ltac img_numAU := let v := eval vm_compute in AddrAU.img_hi in change AddrAU.img_hi with v.
Ltac img_numAU_in H := let v := eval vm_compute in AddrAU.img_hi in change AddrAU.img_hi with v in H.

(** the walk's auipc forms of the two strings (           's AU_A04_walkF AU4_FMT / AU4_OUT) are the AddrAU names *)
Lemma AU4_FMT_eq : (addr! (AddrAU.p_target_run__d5c - 1528)) = AddrAU.d___str__45.
Proof. vm_compute. reflexivity. Qed.
Lemma AU4_OUT_eq : (addr! (AddrAU.p_target_run__da8 - 1924)) = AddrAU.d___str__40.
Proof. vm_compute. reflexivity. Qed.

(** arm 4's note line and its three facts:          's image-free Pf/A_A04_line (        ), word for word (   ) *)
Module ParamsLine4.
  Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_pieces
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_lines OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zconvs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.
  Local Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
  Proof.
    induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
    destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
  Qed.
  Local Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
  Proof.
    intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
    change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
    rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
  Qed.
  Local Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
  Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
  Definition params_line (lvl st rc pend bits : Z) : list Z :=
    s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
    ++ s" bits=" ++ sdecZ bits ++ DslZlib.nl.
  Lemma params_line_renders : forall lvl st rc pend bits,
    -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
    renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rc; PA_u pend; PA_i bits] (params_line lvl st rc pend bits).
  Proof. intros. unfold params_line, DslZlib.nl. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A4_line.zline_def_params; assumption. Qed.
  Lemma params_line_len : forall lvl st rc pend bits, 1 <= zlength (params_line lvl st rc pend bits) <= 239.
  Proof.
    intros. unfold params_line, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
    pose proof (sdecZ_length lvl) as L1. pose proof (sdecZ_length st) as L2. pose proof (sdecZ_length rc) as L3.
    pose proof (udecZ_length pend) as L4. pose proof (sdecZ_length bits) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
    generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rc).
    generalize dependent (udecZ pend). generalize dependent (sdecZ bits). intros.
    repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
  Qed.
  Lemma params_line_bytes : forall lvl st rc pend bits, Forall (fun ch => 0 <= ch < 256) (params_line lvl st rc pend bits).
  Proof.
    intros. unfold params_line, DslZlib.nl.
    repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
  Qed.
End ParamsLine4.

(** the variadic arguments the note takes: a 64-bit int register, and a sign-extended 32-bit load (lw) *)
Lemma mod64_mod32_4 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma sx32_mod32_4 : forall p, bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (Z.of_N 32) with 32. change (Z.of_N 64) with 64.
  Z.div_mod_to_equations. lia.
Qed.
Lemma arg_i4 : forall i, -2^31 <= i < 2^31 -> NS.arg_staticA (wz i) (PL.PA_i i).
Proof. intros i R. cbn [NS.arg_staticA]. split; [exact R|]. rewrite unsigned_lit_wrap. apply mod64_mod32_4. Qed.
Lemma arg_sxi4 : forall i, -2^31 <= i < 2^31 -> NS.arg_staticA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz i)) (PL.PA_i i).
Proof. intros i R. cbn [NS.arg_staticA]. split; [exact R| apply sx32_mod32_4]. Qed.
Lemma arg_sxu4 : forall u, 0 <= u < 2^32 -> NS.arg_staticA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz u)) (PL.PA_u u).
Proof. intros u R. cbn [NS.arg_staticA]. split; [exact R|]. rewrite sx32_mod32_4. apply Z.mod_small. exact R. Qed.

(** a cell read twice agrees (A_A04_tl.C8_detT,    ) *)
Local Lemma C8_det4 : forall (m : mem) A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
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

Local Lemma wz_mod4 : forall x, Z_to_bv 64 x = Z_to_bv 64 (x mod 2^64).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Zmod_mod. reflexivity.
Qed.

(** the stream's msg cell, from its representation (A_A04_tl.srep_msgT,    ) *)
Local Lemma srep_msg4 : forall (m : mem) L HA pv z ds, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds ->
  exists ma, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.zmsg_defA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)].
Proof.
  intros m L HA pv z ds SR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in SR.
  destruct SR as (ds2 & _ & (S & p & gh & ZS & _) & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & ZM & MC) & _).
  exists ma. split; [exact ZM| exact MC].
Qed.

(** a field's shadow byte inside a block's whole granules: 0 (A_A04_cur.blk_shz_field4,    ) *)
Local Lemma blk_shz_field4 : forall (m : mem) A k off,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k -> A mod 16 = 0 -> 0 <= A -> A + k <= 2^47 ->
  0 <= off -> 8 * (off / 8) + 8 <= k ->
  u8ro psegs m (Z.shiftr (A + off) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m A k off SH A16 A0 AK O0 OK.
  pose proof (SH (off / 8) ltac:(apply Z.div_pos; lia) ltac:(Z.div_mod_to_equations; lia)) as E.
  replace (8 * (off / 8) + 8 <=? k) with true in E by (symmetry; apply Z.leb_le; lia).
  assert (ES : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + off / 8 = Z.shiftr (A + off) 3 + SHB).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  rewrite ES in E.
  assert (R : 0 <= Z.shiftr (A + off) 3 + SHB < 2^47).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi. assert (i = 0%nat) by lia. subst i. cbn [nth_error].
  unfold mrd. rewrite Z.add_0_r. rewrite E. reflexivity.
Qed.

Section Tl4AU.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the three AU sites the arm calls after deflatePending (placed statements) *)
  Hypothesis NSITE : NS.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis RSITE : RS.report_siteGP_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis NMSG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.note_msg_siteAo_stmt LIBA HPA AI glob_shzA.
  (** the deflate texts strm->msg may point at: their shadow and window at glob_shzA (placed statement; the composition
      closes it by Sp.ErrMsgsTopA.errmsgs_topA) *)
  Hypothesis ERRL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA.

  (** a K_DEF slot's stream: 16 bytes into a payload block (p, A, k) of the library arena, with its heap facts
      (A_A04_cur.slot_blk4A,    ) *)
  Local Lemma slot_blk4 : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3)
      (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z),
    MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    exists HA (p : aptrA) A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds
      /\ In (p, A, k) LA /\ pv = A + 16 /\ 128 <= k
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range A k
      /\ rngF RNG A k
      /\ rngF RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (k + 7))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A k.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    destruct LR as [HA LX].
    pose proof LX as (_ & (_ & SLOTS) & _).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTH, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & _ & (blk & INB & EPV & BSZ) & SREP).
    destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    assert (INL : In (p, A, k) LA) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileA.pay_arena_InA _ _ INB).
    assert (IN : In (to_ablock (p, A, k)) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INL).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HP IN)
      as (_ & ABR & R1 & R2 & SH & _).
    exists HA, p, A, k. split; [exact SREP|]. split; [exact INL|]. split; [exact EPV|].
    split; [lia|]. split; [exact ABR|]. split; [exact R1|]. split; [exact R2| exact SH].
  Qed.

  (** a slice of a live heap block, any length, from a granule-aligned start: its shadow facts and footprint as
      dsl_report takes them (A_A04_tl.slice_anyT,    ) *)
  Local Lemma slice_any4 : forall L RNG st LB (m : mem) p A k P n,
    AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    A <= P -> P mod 8 = 0 -> 0 <= n -> P + n <= A + k -> P + 8 <= A + k ->
    shz psegs m P n /\ rngF RNG P n /\ rngF RNG (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros L RNG st LB m p A k P n HP IN H1 H8 H2 H3 H4.
    assert (P0 : 0 <= P).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      cbn in B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. img_numAU_in B0. lia. }
    assert (SHD : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad x = x / 8 + SHB)
      by (intros x; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p A k P 8 HP IN H1 H4 ltac:(lia))
      as (SZ8 & _ & R8 & W8).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in W8. rewrite !SHD in W8.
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
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R8| lia| lia].
      + rewrite N0. cbn [Z.of_nat]. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact W8| |];
          rewrite shadow_of_div; clear - H8 P0; Z.div_mod_to_equations; lia.
    - destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m p A k P n HP IN H1 H3 ltac:(lia))
        as (SZn & _ & Rn & Wn).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in Wn. rewrite !SHD in Wn.
      split; [exact SZn|]. split; [exact Rn|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact Wn| |].
      + rewrite shadow_of_div. clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
      + rewrite shadow_of_div. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - H8 P0 H2 NZ; Z.div_mod_to_equations; lia).
        clear - H8 P0 H2 NZ. Z.div_mod_to_equations. lia.
  Qed.

  (** [note4A]: dsl_note(V, "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n", lvl, st, rc, pend, bits) at sp (the note
      site at the instance; a5 / a6 hold pend / bits as lw loaded them) *)
  Lemma note4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (lvl st rcv pend bits ret sp : Z)
      (x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIBA HPA AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> 0 <= sp <= 2^64 -> sp <= ac_sp F -> sp mod 16 = 0 ->
    -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rcv < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote psa_so set_so_psa (ParamsLine4.params_line lvl st rcv pend bits) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                            /\ NS.note_postA LIBA HPA AI glob_shzA F d c (ParamsLine4.params_line lvl st rcv pend bits) m sp
                                 (wz ret) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz ret) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F))
            (wz AddrAU.d___str__45) (wz lvl) (wz st) (wz rcv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend))
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz bits)) x17
            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (wz NS.A_DSL_NOTE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c lvl st rcv pend bits ret sp x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           FR fc AOK FP MC SF0 SF3 SPL SP0 SPH S16 LVR STR RCR PDR PBR OB FRM.
    eapply (NSITE F RNG d s m c PLZ.ZF_def_params_lvl (ParamsLine4.params_line lvl st rcv pend bits)
              [PL.PA_i lvl; PL.PA_i st; PL.PA_i rcv; PL.PA_u pend; PL.PA_i bits]
              AddrAU.d___str__45 sp [] (wz ret) x5 x6 x7 x8 x9
              (wz lvl) (wz st) (wz rcv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz pend))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (wz bits)) x17
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
    - exact AOK.
    - exact FP.
    - exact MC.
    - exact SF0.
    - exact SF3.
    - exact SPL.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; lia.
    - exact S16.
    - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia.
    - vm_compute; reflexivity.
    - cbn [NS.args_staticA app].
      split; [apply arg_i4; exact LVR|]. split; [apply arg_i4; exact STR|]. split; [apply arg_i4; exact RCR|].
      split; [apply arg_sxu4; exact PDR|]. split; [apply arg_sxi4; exact PBR| exact I].
    - apply ParamsLine4.params_line_renders; assumption.
    - vm_compute; reflexivity.
    - apply ParamsLine4.params_line_len.
    - apply ParamsLine4.params_line_bytes.
    - exact OB.
    - exact FRM.
  Qed.

  (** [report4A]: dsl_report(V, "  out", rc, sc_out, |out|) for a non-empty output in sc_out's buffer (the report site at
      the instance; sc_out's pointer cell and the output's bytes at m) *)
  Lemma report4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (rcv sout ret sp : Z)
      (rcw : word) (out : list Z)
      (x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAc LIBA HPA AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    -2^31 <= rcv < 2^31 -> bv_unsigned rcw mod 2^32 = rcv mod 2^32 ->
    out <> [] -> Z.of_nat (length out) <= 16384 -> Forall (fun b => 0 <= b < 256) out ->
    0 <= sout < 2^64 -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz sout)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m sout (to_bytes out) ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zreport psa_so set_so_psa (DslBytes.s "  out"%string) rcv out d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                            /\ NS.note_postA LIBA HPA AI glob_shzA F d c
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.report_line (DslBytes.s "  out"%string) rcv out) m sp
                                 (wz ret) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz ret) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F))
            (wz AddrAU.d___str__40) rcw (wz sout) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength out))
            x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (wz RS.A_DSL_REPORT) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c rcv sout ret sp rcw out x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
           x30 x31 FR fc AOK FP MC SF0 SF3 SPL SPH S16 RCR RCW ONE OLEN OBY SOR SO OBA OB FRM.
    pose proof AOK as (A32 & ALO & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (proj1 (MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & SCR & HP & _).
    fold (LBa F LA LBL) in HP.
    pose proof SCR as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & _ & SCO & _).
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (B2K & _ & B2T).
    unfold ab3_addr, ab3_size in B2K, B2T. cbn [fst snd] in B2K, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B2K.
    img_numAU_in B2K.
    assert (A2R : 0 < A2 /\ A2 + 16400 <= ATOP) by (clear - B2K B2T AL; lia).
    assert (EDO : sout = A2 + 16).
    { pose proof (C8_det4 m _ _ _ SO (proj1 SCO)) as E. apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by lia. exact E. }
    subst sout.
    pose proof (In_LBa_l F LA LBL _ IN2) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p2 A2 16400 HP IN2B)
      as (_ & (_ & _ & _ & A216) & _).
    destruct (slice_any4 _ _ _ _ m p2 A2 16400 (A2 + 16) (Z.of_nat (length out)) HP IN2B ltac:(lia)
                ltac:(clear - A216; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (SZo & Ro & Ros).
    eapply (RSITE F RNG d s m c (DslBytes.s "  out"%string) out AddrAU.d___str__40 (A2 + 16) rcv sp rcw (wz ret)
              x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
    - exact AOK.
    - exact FP.
    - exact MC.
    - exact SF0.
    - exact SF3.
    - exact SPL.
    - exact SPH.
    - exact S16.
    - vm_compute; reflexivity.
    - vm_compute; discriminate.
    - exact RCR.
    - exact RCW.
    - exact OBY.
    - exact OBA.
    - exact SZo.
    - lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia.
    - left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia.
    - exact Ro.
    - exact Ros.
    - exact OB.
    - exact FRM.
  Qed.

  (** [msg4A]: note_msg(V, s) at a K_DEF slot's stream pv (the note_msg site at the instance, at the invariant's
      witnesses LA LBL errv) *)
  Lemma msg4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3)
      (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv ret sp : Z)
      (x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIBA HPA AI glob_shzA F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
    ac_sp F - ARM_STACK_A + NS.NOTE_STACK_A <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    d_out_bytes d + 239 < 2^63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.note_msg (ptr:=aptrA) psa_so set_so_psa z d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_nsiteSo.note_postAo LIBA HPA AI glob_shzA F d c
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.nm_lineA z) LA LBL errv m sp
                                 (wz ret) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r s' RNG' ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz ret) (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F))
            (wz pv) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.A_NOTE_MSG) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv ret sp x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MO SF0 SF3 SPL SPH S16 SLT NTH PWSL OB FRM.
    pose proof AOK as (A32 & ALO & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ & _ & _ & _ & _ & _ & GLOB & _ & _).
    destruct (slot_blk4 F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (HA & ps & As & ks & SREP & INs & EPV & BSZ & ABR & R1 & R2 & SH).
    pose proof ABR as (BK & K0 & BT & A16).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    img_numAU_in BK.
    assert (AsR : 0 < As /\ As + ks <= ATOP) by (clear - BK BT AL; lia).
    (* ---- s->msg's cell, its shadow byte and footprint; the model's msg as note_msg's site reads it ---- *)
    destruct (srep_msg4 m _ _ pv z ds SREP) as (ma & ZM & C48).
    rewrite (wz_mod4 ma) in C48.
    assert (S48 : u8ro psegs m (shadow_of (pv + 48)) [Z_to_bv 8 0]).
    { replace (shadow_of (pv + 48)) with (Z.shiftr (As + 64) 3 + SHB)
        by (unfold shadow_of; rewrite EPV; replace (As + 16 + 48) with (As + 64) by lia; reflexivity).
      exact (blk_shz_field4 m As ks 64 SH A16 ltac:(clear - AsR; lia) ltac:(clear - AsR AH; lia) ltac:(lia)
               ltac:(clear - BSZ; Z.div_mod_to_equations; lia)). }
    assert (RQ48 : rngF RNG (pv + 48) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R1| clear - EPV BSZ; lia| clear - EPV BSZ; lia]).
    assert (RS48 : rngF RNG (shadow_of (pv + 48)) 1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?shadow_of_div, ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear - EPV BSZ A16 K0 AsR; Z.div_mod_to_equations; lia. }
    assert (MSGN : zs_msg z = MSG_NULL -> ma mod 2^64 = 0).
    { intros EN. destruct ZM as [[_ E0]|(err & EE & ER & _)]; [rewrite E0; reflexivity|].
      exfalso. rewrite EN in EE. revert EE. unfold MSG_NULL, MSG_ERR.
      assert (B : ((err <? -6) || (2 <? err))%bool = false) by (apply Bool.orb_false_iff; split; apply Z.ltb_ge; lia).
      rewrite B. lia. }
    assert (MSGT : zs_msg z <> MSG_NULL -> 0 < ma mod 2^64
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m (ma mod 2^64) (ZApiMisc.zmsg (zs_msg z))).
    { intros NN. destruct ZM as [[EN _]|(err & EE & ER & CL)]; [exfalso; exact (NN EN)|].
      rewrite EE.
      assert (CL' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
                      (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 (ma mod 2^64)).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in CL |- *.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod 8 ma 64) by lia. exact CL. }
      assert (MR : 0 <= ma mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_errmsgbA.errmsgb_A m err (ma mod 2^64) MI ER CL' MR) as (P0 & K).
      destruct (ERRL m MI GLOB err (ma mod 2^64) ER CL' MR) as (SZ & AW).
      split; [exact P0| exact (K SZ AW)]. }
    eapply (NMSG F RNG d s m c LA LBL errv z pv (ma mod 2^64) sp (wz ret)
              x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
    - exact AOK.
    - exact FP.
    - exact MO.
    - exact SF0.
    - exact SF3.
    - exact SPL.
    - exact SPH.
    - exact S16.
    - exact C48.
    - clear - EPV A16. Z.div_mod_to_equations. lia.
    - clear - EPV AsR. lia.
    - left. clear - EPV BSZ AsR ALO. lia.
    - clear - EPV BSZ AsR AH. lia.
    - exact S48.
    - exact RQ48.
    - exact RS48.
    - exact MSGN.
    - exact MSGT.
    - exact OB.
    - exact FRM.
  Qed.
End Tl4AU.
