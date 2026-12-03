(*                      (api r2         , ASan pin         , lps         ;                     ,           's word       ;
   row A_A04):                           = the r2 twin (            same base name, same names) of        
   D17b/DUA/Sp/A_msgbA.v (replay-free by grep -c). Made by                (a1strip: 0 lines;           's relabel_a1: no
   change, the text holds no image number; repath_a1: 5 From lines). No proof line changed: msgb_allA_true's vm_compute
   checks every message copy on the r2 image (J6A/MsgA's r2 msgA_addrs). *)
(*         (r0           ; arm 16's MSGB_A,                  "MSGB_A is yours"): the bytes of the inflate texts
   strm->msg may point at. Every copy J6A/MsgA.msgA_addrs lists for a message id 10 .. 27 is a C string in .rodata:
   the text, its NUL, and the bytes up to the next 8-byte boundary (the interceptor's word reads), all read-only, so
   every memory reads the image's bytes there (mem_inv), as        's A_zmsgA.zmsg_memerrA for Z_MEM_ERROR's text.
     [msg_chkA P str]: one boolean over the image for the copy at P (bytes, NUL, slack, read-only, range, no inner NUL);
     [msg_chkA_ok]: the boolean gives A_notemsgS.msg_strA, with the shadow and the window as premises (they are the
       instance's global shadow:          's MsgsTopA.msgs_lawA);
     [msgb_A]: the law an arm takes as MSGB_A (arm 16; arms 13, 18, 20 and every arm that calls note_msg on an inflate
       stream), all 32 copies checked once by computation.
   Image-only: it reads psegs and nothing an arm writes. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgS A_zmsgA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma bv8_roundA : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof.
  intros b Hb. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. exact Hb.
Qed.

Lemma map_bv8A : forall str, Forall (fun b => 0 <= b < 256) str -> map bv_unsigned (map (Z_to_bv 8) str) = str.
Proof.
  induction str as [|b str IH]; intros F; [reflexivity|]. inversion F as [|? ? Hb F']; subst.
  change (map bv_unsigned (map (Z_to_bv 8) (b :: str))) with (bv_unsigned (Z_to_bv 8 b) :: map bv_unsigned (map (Z_to_bv 8) str)).
  rewrite bv8_roundA by exact Hb. f_equal. exact (IH F').
Qed.

(** the slack: the bytes after the NUL up to the next 8-byte boundary *)
Definition msg_slackA (P : Z) (str : list Z) : nat := Z.to_nat ((- (P + Prelim.zlength str + 1)) mod 8).

(** the copy at P holds str, its NUL and the slack, all read-only; str has no NUL, its values are bytes; P in the image *)
Definition msg_chkA (P : Z) (str : list Z) : bool :=
  let n := (length str + S (msg_slackA P str))%nat in
  match rdn psegs (fun _ => None) (wa P) n with
  | Some l =>
      (0 <? Prelim.zlength str)
      && forallb (fun i => ro_addr psegs (wa (P + Z.of_nat i))) (seq 0 n)
      && (if list_eq_dec Z.eq_dec (map bv_unsigned (firstn (S (length str)) l)) (str ++ [0]) then true else false)
      && negb (existsb (Z.eqb 0) str)
      && forallb (fun b => (0 <=? b) && (b <? 256)) str
      && (AddrA.img_lo <=? P)
      && (P + Prelim.zlength str + 1 + Z.of_nat (msg_slackA P str) <=? AddrA.img_hi)
  | None => false
  end.

Lemma msg_chkA_ok : forall (m : word -> option byte) P str, mem_inv psegs m -> msg_chkA P str = true ->
  shz psegs m P (Prelim.zlength str + 1) -> Callee6a.asan_win m P (Prelim.zlength str + 1) ->
  A_notemsgS.msg_strA m P str.
Proof.
  intros m P str MI CK SHZ AW. unfold msg_chkA in CK. cbv zeta in CK.
  set (k := msg_slackA P str) in *.
  destruct (rdn psegs (fun _ => None) (wa P) (length str + S k)) as [l|] eqn:RD; [|discriminate CK].
  rewrite !andb_true_iff in CK.
  destruct CK as ((((((C0 & CRO) & CEQ) & CNZ) & CRG) & CLO) & CHI).
  apply Z.ltb_lt in C0. apply Z.leb_le in CLO. apply Z.leb_le in CHI.
  destruct (list_eq_dec Z.eq_dec (map bv_unsigned (firstn (S (length str)) l)) (str ++ [0])) as [EQ|];
    [|discriminate CEQ].
  rewrite forallb_forall in CRO, CRG.
  assert (RG : Forall (fun b => 0 <= b < 256) str).
  { apply Forall_forall. intros b Hb. specialize (CRG b Hb). apply andb_true_iff in CRG as [R1 R2].
    apply Z.leb_le in R1. apply Z.ltb_lt in R2. lia. }
  pose proof (rdn_length _ _ _ _ _ RD) as LL.
  assert (FS : firstn (S (length str)) l = Stdio.to_bytes str ++ [Z_to_bv 8 0]).
  { apply A_zmsgA.bytes_eq_unsignedA. rewrite EQ, map_app. unfold Stdio.to_bytes. rewrite map_bv8A by exact RG.
    reflexivity. }
  assert (LS : l = Stdio.to_bytes str ++ Z_to_bv 8 0 :: skipn (S (length str)) l).
  { rewrite <- (firstn_skipn (S (length str)) l) at 1. rewrite FS, <- app_assoc. reflexivity. }
  assert (LK : length (skipn (S (length str)) l) = k) by (rewrite length_skipn; lia).
  unfold A_notemsgS.msg_strA.
  exists (skipn (S (length str)) l).
  split.
  { rewrite LK. change (Z_to_bv 64 P) with (wa P).
    rewrite A_zmsgA.rdn_rom_memA; [| exact MI| intros i Hi; apply CRO; apply in_seq; lia].
    rewrite RD. f_equal. exact LS. }
  split.
  { intros HI. unfold Stdio.to_bytes in HI. apply in_map_iff in HI as (b & Eb & Hb).
    rewrite Forall_forall in RG. pose proof (RG b Hb) as Rb.
    apply (f_equal bv_unsigned) in Eb. rewrite !bv8_roundA in Eb by lia. subst b.
    assert (EX : existsb (Z.eqb 0) str = true) by (apply existsb_exists; exists 0; split; [exact Hb| reflexivity]).
    rewrite EX in CNZ. discriminate CNZ. }
  split.
  { rewrite LK. subst k. unfold msg_slackA. rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia). lia. }
  split; [exact RG|].
  split; [lia|].
  split; [rewrite LK; lia|].
  split; [exact SHZ| exact AW].
Qed.

(** all 32 copies of the 18 texts, checked once *)
Definition msgb_allA : bool :=
  forallb (fun msg => forallb (fun p => (0 <? p) && msg_chkA p (ZApiMisc.zmsg msg)) (MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma msgb_allA_true : msgb_allA = true.
Proof. vm_compute. reflexivity. Qed.

(** MSGB_A: the law, in arm 16's Section-hypothesis form *)
Theorem msgb_A : forall m msg p, mem_inv psegs m -> 10 <= msg <= 27 -> In p (MsgA.msgA_addrs msg) ->
  0 < p /\ (shz psegs m p (Prelim.zlength (ZApiMisc.zmsg msg) + 1) ->
            Callee6a.asan_win m p (Prelim.zlength (ZApiMisc.zmsg msg) + 1) ->
            A_notemsgS.msg_strA m p (ZApiMisc.zmsg msg)).
Proof.
  intros m msg p MI R I. pose proof msgb_allA_true as B. unfold msgb_allA in B.
  rewrite forallb_forall in B.
  assert (IM : In msg (map Z.of_nat (seq 10 18))).
  { replace msg with (Z.of_nat (Z.to_nat msg)) by lia. apply in_map. apply in_seq. lia. }
  specialize (B msg IM). rewrite forallb_forall in B. specialize (B p I).
  apply andb_true_iff in B as [B0 B1]. apply Z.ltb_lt in B0.
  split; [exact B0|]. intros SHZ AW. exact (msg_chkA_ok m p _ MI B1 SHZ AW).
Qed.
