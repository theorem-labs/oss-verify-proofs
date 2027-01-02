(*                         (                   ;                     one form,            / RELABEL RULE):
                                , EDITION 2, SUPERSEDES my          (published       , queued for     , never placed;
   nothing imports it): the AU relabel of           's D17b/DUA/Tr2/Sp/A_errmsgbA.v          by              
   (                  5 path rewrites, AddrA. -> AddrAU. 3, 0 REVIEW lines). A_zmsgA has no DUAU twin: its two uses
   (rdn_rom_memA, bytes_eq_unsignedA) name AU A_msgbA's RULING     restatements (Local Lemmas, same names and proofs) by
   their full names, and A_zmsgA's Require is dropped (                   point (a)). Nothing else changed.
   The ASan header, as it applies (A_zmsgA.rdn_rom_memA = A_msgbA.rdn_rom_memA on the AU): *)
(*                       (api r2         , ASan pin         , lps         ; NEW; the     's              , one form with
   the AU build:            's sheet                                             md5         , item 2): the BYTES of the
   deflate texts strm->msg may point at, z_errmsg[2 - err] for err in -6 .. 2, the twin of A_msgbA.msgb_A. Each is a C
   string in .rodata: the text, its NUL and the bytes up to the next 8-byte boundary, all read-only, so every memory
   reads the image's bytes there (mem_inv; A_zmsgA.rdn_rom_memA).
     [errmsg_chkA P str]: A_msgbA.msg_chkA WITHOUT its (0 <? zlength str) conjunct: err = 0 is the EMPTY text
       (z_errmsg[2] = ""), where that conjunct is false, and A_notemsgS.msg_strA does not need it (the sheet's TRAP);
     [errmsg_chkA_ok]: the boolean gives msg_strA, with the shadow and the window as premises (A_msgbA.msg_chkA_ok's
       proof without the conjunct);
     [errmsgb_A]: the sheet's statement, all nine entries checked once by computation.
   Image-only: NOT a hypothesis of any statement; the SD top's proof imports it, as the SI top imports A_msgbA.msgb_A.
   Statements and proofs only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS A_msgbA ErrMsgsA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the copy at P holds str, its NUL and the slack, all read-only; str has no NUL, its values are bytes; P in the
    image (A_msgbA.msg_chkA without the nonempty conjunct) *)
Definition errmsg_chkA (P : Z) (str : list Z) : bool :=
  let n := (length str + S (A_msgbA.msg_slackA P str))%nat in
  match rdn psegs (fun _ => None) (wa P) n with
  | Some l =>
      forallb (fun i => ro_addr psegs (wa (P + Z.of_nat i))) (seq 0 n)
      && (if list_eq_dec Z.eq_dec (map bv_unsigned (firstn (S (length str)) l)) (str ++ [0]) then true else false)
      && negb (existsb (Z.eqb 0) str)
      && forallb (fun b => (0 <=? b) && (b <? 256)) str
      && (AddrAU.img_lo <=? P)
      && (P + Prelim.zlength str + 1 + Z.of_nat (A_msgbA.msg_slackA P str) <=? AddrAU.img_hi)
  | None => false
  end.

Lemma errmsg_chkA_ok : forall (m : word -> option byte) P str, mem_inv psegs m -> errmsg_chkA P str = true ->
  shz psegs m P (Prelim.zlength str + 1) -> Callee6a.asan_win m P (Prelim.zlength str + 1) ->
  A_notemsgS.msg_strA m P str.
Proof.
  intros m P str MI CK SHZ AW. unfold errmsg_chkA in CK. cbv zeta in CK.
  set (k := A_msgbA.msg_slackA P str) in *.
  destruct (rdn psegs (fun _ => None) (wa P) (length str + S k)) as [l|] eqn:RD; [|discriminate CK].
  rewrite !andb_true_iff in CK.
  destruct CK as (((((CRO & CEQ) & CNZ) & CRG) & CLO) & CHI).
  apply Z.leb_le in CLO. apply Z.leb_le in CHI.
  destruct (list_eq_dec Z.eq_dec (map bv_unsigned (firstn (S (length str)) l)) (str ++ [0])) as [EQ|];
    [|discriminate CEQ].
  rewrite forallb_forall in CRO, CRG.
  assert (RG : Forall (fun b => 0 <= b < 256) str).
  { apply Forall_forall. intros b Hb. specialize (CRG b Hb). apply andb_true_iff in CRG as [R1 R2].
    apply Z.leb_le in R1. apply Z.ltb_lt in R2. lia. }
  pose proof (rdn_length _ _ _ _ _ RD) as LL.
  assert (FS : firstn (S (length str)) l = Stdio.to_bytes str ++ [Z_to_bv 8 0]).
  { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_msgbA.bytes_eq_unsignedA. rewrite EQ, map_app. unfold Stdio.to_bytes. rewrite A_msgbA.map_bv8A by exact RG.
    reflexivity. }
  assert (LS : l = Stdio.to_bytes str ++ Z_to_bv 8 0 :: skipn (S (length str)) l).
  { rewrite <- (firstn_skipn (S (length str)) l) at 1. rewrite FS, <- app_assoc. reflexivity. }
  assert (LK : length (skipn (S (length str)) l) = k) by (rewrite length_skipn; lia).
  unfold A_notemsgS.msg_strA.
  exists (skipn (S (length str)) l).
  split.
  { rewrite LK. change (Z_to_bv 64 P) with (wa P).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_msgbA.rdn_rom_memA; [| exact MI| intros i Hi; apply CRO; apply in_seq; lia].
    rewrite RD. f_equal. exact LS. }
  split.
  { intros HI. unfold Stdio.to_bytes in HI. apply in_map_iff in HI as (b & Eb & Hb).
    rewrite Forall_forall in RG. pose proof (RG b Hb) as Rb.
    apply (f_equal bv_unsigned) in Eb. rewrite !A_msgbA.bv8_roundA in Eb by lia. subst b.
    assert (EX : existsb (Z.eqb 0) str = true) by (apply existsb_exists; exists 0; split; [exact Hb| reflexivity]).
    rewrite EX in CNZ. discriminate CNZ. }
  split.
  { rewrite LK. subst k. unfold A_msgbA.msg_slackA. rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia). lia. }
  split; [exact RG|].
  split; [lia|].
  split; [rewrite LK; lia|].
  split; [exact SHZ| exact AW].
Qed.

(** all nine entries, checked once *)
Definition errmsgb_allA : bool :=
  forallb (fun err =>
    match ErrMsgsA.errp_rdA err with
    | Some p => (0 <? p) && errmsg_chkA p (ZApiMisc.zmsg (ZIface.MSG_ERR err))
    | None => false
    end)
    (map (fun k => Z.of_nat k - 6) (seq 0 9)).

Lemma errmsgb_allA_true : errmsgb_allA = true.
Proof. vm_compute. reflexivity. Qed.

(** the bytes, in the sheet's form *)
Theorem errmsgb_A : forall m err p, mem_inv psegs m -> -6 <= err <= 2 ->
    MemRel.cell Segs6a.s6a_segs (fun _ => None) (AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p -> 0 <= p < 2 ^ 64 ->
    0 < p /\ (shz psegs m p (Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR err)) + 1) ->
              Callee6a.asan_win m p (Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR err)) + 1) ->
              A_notemsgS.msg_strA m p (ZApiMisc.zmsg (ZIface.MSG_ERR err))).
Proof.
  intros m err p MI R C P64. pose proof (ErrMsgsA.errp_rdA_cell err p C P64) as E.
  pose proof errmsgb_allA_true as B. unfold errmsgb_allA in B.
  rewrite forallb_forall in B. specialize (B err (ErrMsgsA.errs_inA err R)). rewrite E in B.
  apply andb_true_iff in B as [B0 B1]. apply Z.ltb_lt in B0.
  split; [exact B0|]. intros SHZ AW. exact (errmsg_chkA_ok m p _ MI B1 SHZ AW).
Qed.
