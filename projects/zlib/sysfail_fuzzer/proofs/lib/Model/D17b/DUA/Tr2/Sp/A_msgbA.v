(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require A_notemsgS A_zmsgA.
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

 
Definition msg_slackA (P : Z) (str : list Z) : nat := Z.to_nat ((- (P + Prelim.zlength str + 1)) mod 8).

 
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

 
Definition msgb_allA : bool :=
  forallb (fun msg => forallb (fun p => (0 <? p) && msg_chkA p (ZApiMisc.zmsg msg)) (MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma msgb_allA_true : msgb_allA = true.
Proof. vm_compute. reflexivity. Qed.

 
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
