(*         (ASan arm 4 [def_params],           ): A4A's Section hypothesis ZERRA (the z_errmsg text a deflate stream's
   msg can point at, err in -6 .. 2: z_errmsg[2 - err]) PROVED at the composition's glob_shzA
   (GlobShzTopA.glob_shzTopA), by computation over the image, as        's A_zmsgA.zmsg_memerrA for one entry and
   A_msgbA.msgb_A / MsgsTopA.msgs_topA for the inflate texts:
   - zerr_chk / zerr_chk_ok: A_msgbA.msg_chkA without its `0 < length` test (ERR_MSG(Z_OK) is "", and A_notemsgS r2's
     msg_strA no longer asks for it);
   - zerr_okb: the nine table entries at once: the pointer the image holds, its text checked, and its ASan globals row
     (the text and its NUL) outside the RELRO globals;
   - zerr_lawA glob_shzA: ZERRA's statement over an abstract glob_shzA; zerr_topA: the law at glob_shzTopA.
   Image-only besides the global shadow. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import PropExec Mem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a Segs6a GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgS A_zmsgA A_msgbA GlobShzTopA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the copy at P holds str, its NUL and the slack, all read-only; str has no NUL, its values are bytes; P in the
    image *)
Definition zerr_chk (P : Z) (str : list Z) : bool :=
  let n := (length str + S (A_msgbA.msg_slackA P str))%nat in
  match rdn psegs (fun _ => None) (wa P) n with
  | Some l =>
      forallb (fun i => ro_addr psegs (wa (P + Z.of_nat i))) (seq 0 n)
      && (if list_eq_dec Z.eq_dec (map bv_unsigned (firstn (S (length str)) l)) (str ++ [0]) then true else false)
      && negb (existsb (Z.eqb 0) str)
      && forallb (fun b => (0 <=? b) && (b <? 256)) str
      && (AddrA.img_lo <=? P)
      && (P + Prelim.zlength str + 1 + Z.of_nat (A_msgbA.msg_slackA P str) <=? AddrA.img_hi)
  | None => false
  end.

Lemma zerr_chk_ok : forall (m : word -> option byte) P str, mem_inv psegs m -> zerr_chk P str = true ->
  shz psegs m P (Prelim.zlength str + 1) -> Callee6a.asan_win m P (Prelim.zlength str + 1) ->
  A_notemsgS.msg_strA m P str.
Proof.
  intros m P str MI CK SHZ AW. unfold zerr_chk in CK. cbv zeta in CK.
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
  { apply A_zmsgA.bytes_eq_unsignedA. rewrite EQ, map_app. unfold Stdio.to_bytes. rewrite A_msgbA.map_bv8A by exact RG.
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

(** the pointer z_errmsg[2 - err] holds in the image *)
Definition zerr_P (err : Z) : option Z :=
  option_map bytes_le_to_Z (rdn psegs (fun _ => None) (SymEx2Expr.zw (AddrA.d_z_errmsg + 8 * (2 - err))) 8).

(** the nine entries, checked once *)
Definition zerr_okb : bool :=
  forallb (fun err =>
    match zerr_P err with
    | Some P =>
        (0 <? P) && zerr_chk P (ZApiMisc.zmsg (ZIface.MSG_ERR err))
        && existsb (fun r => (fst r =? P) && (snd r =? Prelim.zlength (ZApiMisc.zmsg (ZIface.MSG_ERR err)) + 1))
                   GlobShzA.ASAN_GLOBALS_A
        && (P <? (AddrA.seg1_lo + 0x1000))
    | None => false
    end)
    (map (fun i => Z.of_nat i - 6) (seq 0 9)).

Lemma zerr_okb_true : zerr_okb = true.
Proof. vm_compute. reflexivity. Qed.

Section ZerrTop.
  Context {rc : runConstT}.

  (** ZERRA's statement (A4A), over an arm's abstract glob_shzA *)
  Definition zerr_lawA (glob_shzA : (word -> option byte) -> Prop) : Prop :=
    forall (m : word -> option byte) err p, mem_inv psegs m -> glob_shzA m -> -6 <= err <= 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs
        (fun _ => None) (AddrA.d_z_errmsg + 8 * (2 - err)) 8 p ->
      0 < p mod 2^64 /\ A_notemsgS.msg_strA m (p mod 2^64) (ZApiMisc.zmsg (ZIface.MSG_ERR err)).

  (** the law at the composition's glob_shzA *)
  Theorem zerr_topA : zerr_lawA GlobShzTopA.glob_shzTopA.
  Proof.
    intros m err p MI G R C.
    pose proof zerr_okb_true as B. unfold zerr_okb in B. rewrite forallb_forall in B.
    assert (IE : In err (map (fun i => Z.of_nat i - 6) (seq 0 9))).
    { apply in_map_iff. exists (Z.to_nat (err + 6)). split; [lia | apply in_seq; lia]. }
    specialize (B err IE).
    destruct (zerr_P err) as [P|] eqn:EP; [| discriminate B].
    rewrite !andb_true_iff in B. destruct B as (((B0 & CK) & EX) & NR).
    apply Z.ltb_lt in B0. apply Z.ltb_lt in NR.
    assert (PE : p mod 2^64 = P).
    { unfold MemRel.cell in C. change Segs6a.s6a_segs with psegs in C.
      unfold zerr_P in EP.
      rewrite <- (Z_to_le_bytes_mod 8 p 64) in C by lia.
      apply (f_equal (option_map bytes_le_to_Z)) in C. rewrite EP in C.
      assert (C' : P = bytes_le_to_Z (Z_to_le_bytes 8 (p mod 2^64)))
        by exact (f_equal (fun o => match o with Some z => z | None => 0 end) C).
      rewrite bytes_le_to_Z_to_le_bytes in C' by (apply Z.mod_pos_bound; lia).
      change (8 * Z.of_nat 8) with 64 in C'. rewrite Z.mod_mod in C' by lia. lia. }
    rewrite PE. split; [exact B0|].
    apply existsb_exists in EX as ([P' n] & IN & EQ).
    cbn [fst snd] in EQ. apply andb_true_iff in EQ as [E1 E2]. apply Z.eqb_eq in E1, E2. subst P' n.
    assert (NRG : ~ GlobShzA.relro_globA P) by (unfold GlobShzA.relro_globA; lia).
    destruct (GlobShzA.glob_okA m P _ (GlobShzTopA.gs_tabTopA m G) IN NRG) as (SHZ & AW).
    exact (zerr_chk_ok m P _ MI CK SHZ AW).
  Qed.
End ZerrTop.
