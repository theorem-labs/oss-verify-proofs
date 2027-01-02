(*                         (                   ;                     one form,            / RELABEL RULE):
                              , EDITION 2, SUPERSEDES my          (published       , queued for     , never placed;
   nothing placed imports it): the AU relabel of           's                                     by              
   (                  10 path rewrites, AddrA. -> AddrAU. 4). Its one REVIEW-RSEG line (errmsgs_rows_okb's page bound
   AddrA.seg1_lo + 0x1000) is the AU canonical AddrAU.seg0_hi + 0x1000, as in AU MsgsTopA. Nothing else changed.
   The ASan header, as it applies: *)
(*                       (api r2         , ASan pin         , lps         ; NEW; the     's              , one form with
   the AU build:            's sheet                                             md5         , item 1, DUA twin by
   RULING      D17b.DUAU -> D17b.DUA, AddrAU -> AddrA, DAUImg -> DAImg, same base and declaration names).
   The deflate twin of MsgsTopA: the global shadow of the deflate texts strm->msg may point at, z_errmsg[2 - err] for
   err in -6 .. 2 (ERR_MSG err). Each entry is a row of GlobShzA.ASAN_GLOBALS_A whose size is the text's length plus
   its NUL, in .rodata (below the R segment's end page, so none of the RELRO globals).
     [errmsgs_lawA glob_shzA]: the law the SD top takes as ERRMSGS (the sheet's text word for word; the range premise
       0 <= p < 2 ^ 64 because MemRel.cell .. 8 p holds at p + k * 2 ^ 64 too, where shz is false);
     [errp_rdA] / [errp_rdA_cell]: the image's pointer at z_errmsg[2 - err], and the cell premise read through it;
     [errmsgs_rowsA]: the rows, checked once by computation (errmsgs_rows_okb, as MsgsTopA.msgs_rows_okb).
   The law at the composition's glob_shzA is Sp/ErrMsgsTopA.errmsgs_topA; the bytes are Sp/A_errmsgbA.errmsgb_A.
   Statements and proofs only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a GlobShzA Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr MemRel.
Import ListNotations.
Open Scope Z_scope.

Section ErrMsgsA.
Context {rc : runConstT}.

(** the law (ERRMSGS) *)
Definition errmsgs_lawA (glob_shzA : (word -> option byte) -> Prop) : Prop :=
  forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> glob_shzA m ->
  forall err p, -6 <= err <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (fun _ => None) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p ->
    0 <= p < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err)) + 1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err)) + 1).

(** the image's pointer at z_errmsg[2 - err]; read with the rdn MemRel.cell unfolds to (AgentSubmission.PropExec's,
    not Lib.PropExec's), so the cell rewrites into it syntactically *)
Definition errp_rdA (err : Z) : option Z :=
  option_map bytes_le_to_Z
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn psegs (fun _ => None)
       (SymEx2Expr.zw (AddrAU.d_z_errmsg + 8 * (2 - err))) 8).

Lemma errp_rdA_cell : forall err p,
  MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p -> 0 <= p < 2 ^ 64 ->
  errp_rdA err = Some p.
Proof.
  intros err p C P64. unfold MemRel.cell in C. change Segs6a.s6a_segs with psegs in C.
  apply (f_equal (option_map bytes_le_to_Z)) in C.
  unfold errp_rdA. rewrite C. cbn [option_map]. f_equal.
  rewrite bytes_le_to_Z_to_le_bytes by lia. change (8 * Z.of_nat 8) with 64. apply Z.mod_small. lia.
Qed.

(** the nine err values -6 .. 2 *)
Lemma errs_inA : forall err, -6 <= err <= 2 -> In err (map (fun k => Z.of_nat k - 6) (seq 0 9)).
Proof.
  intros err R. replace err with (Z.of_nat (Z.to_nat (err + 6)) - 6) by lia.
  apply (in_map (fun k => Z.of_nat k - 6)). apply in_seq. lia.
Qed.

(** the rows, as one boolean over the nine entries; "below the R segment's end page" keeps each out of the RELRO
    globals (as MsgsTopA.msgs_rows_okb) *)
Definition errmsgs_rows_okb : bool :=
  forallb (fun err =>
    match errp_rdA err with
    | Some p =>
        existsb (fun r => (fst r =? p) && (snd r =? Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR err)) + 1))
          GlobShzA.ASAN_GLOBALS_A
        && (p <? (AddrAU.seg0_hi + 0x1000))
    | None => false
    end)
    (map (fun k => Z.of_nat k - 6) (seq 0 9)).

Lemma errmsgs_rows_okb_true : errmsgs_rows_okb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma errmsgs_rowsA : forall err p, -6 <= err <= 2 ->
    MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p -> 0 <= p < 2 ^ 64 ->
    In (p, Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR err)) + 1) GlobShzA.ASAN_GLOBALS_A /\ ~ GlobShzA.relro_globA p.
Proof.
  intros err p R C P64. pose proof (errp_rdA_cell err p C P64) as E.
  pose proof errmsgs_rows_okb_true as B. unfold errmsgs_rows_okb in B.
  rewrite forallb_forall in B. specialize (B err (errs_inA err R)). rewrite E in B.
  apply andb_true_iff in B as [EX NR]. apply existsb_exists in EX as ([P n] & IN & EQ).
  cbn [fst snd] in EQ. apply andb_true_iff in EQ as [E1 E2]. apply Z.eqb_eq in E1, E2. subst P n.
  split; [exact IN|].
  unfold GlobShzA.relro_globA. apply Z.ltb_lt in NR. lia.
Qed.
End ErrMsgsA.
