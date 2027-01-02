(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 inflate state rep), from live (twin tkmx; not a d10 row): ported as pc-inflate ported              to 1.4 (t14): isA_cells gains reqwrap (20) and a zero pad (36), reqbits (64) and a zero pad (84); next / CDyn codes +1368 -> +1384; isT +7144 -> +7160; lens / work / codes +152 / +792 / +1368 -> +168 / +808 / +1384; the head bound 152 -> 168; the block 7160 -> 7176. Not built. *)
(* [N4a]                     c14 W5A/A/ZG_irep.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (1) *)
(* w5a-carry (            ): A/ZG_irep.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow Asan.A.ZG_dview
  Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record iimg : Type := mkIimg {
  ii_top : Z;
  ii_zcalloc : Z;
  ii_zcfree : Z;
  ii_lenfix : Z;
  ii_distfix : Z;
  ii_order : Z;
  ii_errmsg : list Z;
  ii_imsgs : list Z
}.

Definition imsg_ptr (I : iimg) (k : Z) : Z :=
  if k <? 0 then 0 else if k <? 10 then nth (Z.to_nat k) (ii_errmsg I) 0 else nth (Z.to_nat (k - 10)) (ii_imsgs I) 0.

Definition cp_addr (I : iimg) (L : ilay) (p : codeptr) : Z :=
  match p with CDyn ofs => il_As L + 1384 + 4 * ofs | CLenfix => ii_lenfix I | CDistfix => ii_distfix I end.

Definition ichunk_ok (I : iimg) (A n : Z) : Prop := 0 < A /\ A mod 16 = 0 /\ A + n <= 2^47 /\ (A + n <= 0x10000 \/ ii_top I <= A).

Definition istrm_ok (I : iimg) (S : Z) : Prop := 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ii_top I <= S.

Definition ilay_okA (I : iimg) (L : ilay) (s : inflate_state) : Prop :=
  ichunk_ok I (il_As L) ZI_SIZE /\ istrm_ok I (il_S L)
  /\ apart (il_S L) 112 (il_As L) ZI_SIZE /\ sh_apart (il_S L) (il_As L) ZI_SIZE /\ sh_apart (il_S L) (il_S L) 112
  /\ (is_window_blk s <> None ->   (* [N4a] the window block is the stream's 1 << wbits (was ZI_WIN = 32768) *)
        ichunk_ok I (il_Aw L) (iwsz s) /\ apart (il_As L) ZI_SIZE (il_Aw L) (iwsz s) /\ apart (il_S L) 112 (il_Aw L) (iwsz s) /\ sh_apart (il_S L) (il_Aw L) (iwsz s)).

Definition ilay_below (L : ilay) (s : inflate_state) (lo hi : Z) : Prop :=
  0x10000 <= lo /\ il_As L + ZI_SIZE <= lo /\ (is_window_blk s <> None -> il_Aw L + iwsz s <= lo) /\ il_S L + 112 <= lo /\ lo <= hi.   (* [N4a] *)

Definition ichunks (L : ilay) (s : inflate_state) : list (Z * Z) :=
  match is_window_blk s with Some _ => [(il_Aw L, iwsz s)] | None => [] end ++ [(il_As L, ZI_SIZE)].   (* [N4a] *)

Definition in_iblocks (L : ilay) (s : inflate_state) (a : Z) : Prop :=
  il_As L <= a < il_As L + ZI_SIZE \/ (is_window_blk s <> None /\ il_Aw L <= a < il_Aw L + iwsz s).   (* [N4a] *)

Section Groups.
Variables (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state).

Definition isA_cells : list cell :=
  [C8 (wz (il_S L));
   C4 (wz (is_mode s)); C4 (wz (is_last s)); C4 (wz (is_wrap s)); C4 (wz (is_reqwrap s)); C4 (wz (is_havedict s)); C4 (wz (is_flags s)); C4 (wz (is_dmax s)); C4 (wz 0);   (* [A14] reqwrap at 20, a pad at 36 *)
   C8 (wz (is_check s)); C8 (wz (is_total s)); C8 (wz (is_head s));
   C4 (wz (is_reqbits s)); C4 (wz (is_wbits s)); C4 (wz (is_wsize s)); C4 (wz (is_whave s)); C4 (wz (is_wnext s)); C4 (wz 0);   (* [A14] reqbits at 64, a pad at 84 *)
   C8 (wz (win_addr L (is_window_blk s)));
   C8 (wz (is_hold s)); C4 (wz (is_bits s)); C4 (wz (is_length s)); C4 (wz (is_offset s)); C4 (wz (is_extra s));
   C8 (wz (cp_addr I L (is_lencode s))); C8 (wz (cp_addr I L (is_distcode s)));
   C4 (wz (is_lenbits s)); C4 (wz (is_distbits s)); C4 (wz (is_ncode s)); C4 (wz (is_nlen s)); C4 (wz (is_ndist s)); C4 (wz (is_have s));
   C8 (wz (il_As L + 1384 + 4 * is_next s))].
Definition isA : Prop := rw_cells segs m (il_As L) isA_cells.
Definition isT : Prop := exists pad, rw_cells segs m (il_As L + 7160) (isT_cells s pad).
Definition ilens : Prop := u16arr segs m (il_As L + 168) (av16 (is_lens s) 320).
Definition iwork : Prop := u16arr segs m (il_As L + 808) (av16 (is_work s) 288).
Definition icodes : Prop := u32arr segs m (il_As L + 1384) (av32 (is_codes s) 1444).
Definition iwin : Prop :=
  match is_window_blk s with Some _ => u8arr segs m (il_Aw L) (av8 (is_window s) (iwsz s)) | None => True end.   (* [N4a] *)
End Groups.

Record IST (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) : Prop := mkIST {
  ist_A : isA I segs m L s;
  ist_T : isT segs m L s;
  ist_lens : ilens segs m L s;
  ist_work : iwork segs m L s;
  ist_codes : icodes segs m L s;
  ist_win : iwin segs m L s;
  ist_arrs : iarrs s;
  ist_lay : ilay_okA I L s
}.

Definition izs_priv_cells (I : iimg) (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (imsg_ptr I msg)); C8 (wz (il_As L)); C8 (wz (ii_zcalloc I)); C8 (wz (ii_zcfree I)); C8 (wz 0);
   C4 dt; CB 4 p3; C8 (wz adler); C8 resv].

Definition izs_call_cells (I : iimg) (L : ilay) (c : icall) (p1 p2 : list byte) (dt : word) (p3 : list byte) (resv : word) : list cell :=
  [C8 (wz (il_NI L + ic_next_in c)); C4 (wz (ic_avail_in c)); CB 4 p1; C8 (wz (ic_total_in c));
   C8 (wz (il_NO L + ic_next_out c)); C4 (wz (ic_avail_out c)); CB 4 p2; C8 (wz (ic_total_out c))]
  ++ izs_priv_cells I L (ic_msg c) (ic_adler c) dt p3 resv.
Definition izs (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (c : icall) : Prop :=
  exists p1 p2 dt p3 resv, rw_cells segs m (il_S L) (izs_call_cells I L c p1 p2 dt p3 resv).

Definition izq (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (z : zstrm) : Prop :=
  exists dt p3 resv, rw_cells segs m (il_S L + 48) (izs_priv_cells I L (zs_msg z) (zs_adler z) dt p3 resv).

Definition IREP (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) (c : icall) : Prop := izs I segs m L c /\ IST I segs m L s.
Definition IREPq (I : iimg) (segs : list Segment) (m : mem) (L : ilay) (s : inflate_state) (z : zstrm) : Prop := izq I segs m L z /\ IST I segs m L s.

Ltac zlit_of_nat B := match type of B with context [Z.of_nat ?n] => let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in B end.

Section Frame.
Variables (I : iimg) (segs : list Segment) (m m' : mem) (L : ilay) (s : inflate_state).

Lemma isA_agree : isA I segs m L s -> agree_iv (il_As L) (il_As L + 168) m m' -> isA I segs m' L s.
Proof. intros H AG. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma isA_munch : forall W, isA I segs m L s -> munch W m m' -> disjoint_from W (il_As L) 168 -> isA I segs m' L s.
Proof.
  intros W H MU D. apply isA_agree; [exact H|]. pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma isT_agree : isT segs m L s -> agree_iv (il_As L + 7160) (il_As L + 7160 + 16) m m' -> isT segs m' L s.
Proof. intros (pad & H) AG. exists pad. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma isT_munch : forall W, isT segs m L s -> munch W m m' -> disjoint_from W (il_As L + 7160) 16 -> isT segs m' L s.
Proof.
  intros W H MU D. apply isT_agree; [exact H|]. destruct H as (pad & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma ilens_agree : ilens segs m L s -> agree_iv (il_As L + 168) (il_As L + 168 + 640) m m' -> ilens segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma ilens_munch : forall W, ilens segs m L s -> munch W m m' -> disjoint_from W (il_As L + 168) 640 -> ilens segs m' L s.
Proof.
  intros W H MU D. apply ilens_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma iwork_agree : iwork segs m L s -> agree_iv (il_As L + 808) (il_As L + 808 + 576) m m' -> iwork segs m' L s.
Proof. intros H AG. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length. exact AG. Qed.
Lemma iwork_munch : forall W, iwork segs m L s -> munch W m m' -> disjoint_from W (il_As L + 808) 576 -> iwork segs m' L s.
Proof.
  intros W H MU D. apply iwork_agree; [exact H|]. pose proof (u16arr_bound segs m _ _ H) as B. rewrite av16_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma icodes_agree : icodes segs m L s -> agree_iv (il_As L + 1384) (il_As L + 1384 + 5776) m m' -> icodes segs m' L s.
Proof. intros H AG. apply (u32arr_agree segs m); [exact H|]. rewrite av32_length. exact AG. Qed.
Lemma icodes_munch : forall W, icodes segs m L s -> munch W m m' -> disjoint_from W (il_As L + 1384) 5776 -> icodes segs m' L s.
Proof.
  intros W H MU D. apply icodes_agree; [exact H|]. pose proof (u32arr_bound segs m _ _ H) as B. rewrite av32_length in B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma iwin_agree : iwin segs m L s -> (is_window_blk s <> None -> agree_iv (il_Aw L) (il_Aw L + iwsz s) m m') -> iwin segs m' L s.   (* [N4a] *)
Proof.
  unfold iwin. destruct (is_window_blk s); [|intros; exact Logic.I].
  intros H AG. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, iwsz_nat. apply AG. discriminate.   (* [N4a] *)
Qed.
Lemma iwin_munch : forall W, iwin segs m L s -> munch W m m' ->
  (is_window_blk s <> None -> disjoint_from W (il_Aw L) (iwsz s)) -> iwin segs m' L s.   (* [N4a] *)
Proof.
  intros W H MU D. apply iwin_agree; [exact H|]. intros NE. unfold iwin in H. destruct (is_window_blk s) eqn:E; [|exfalso; apply NE; reflexivity].
  pose proof (u8arr_bound segs m _ _ H) as B. rewrite av8_length, iwsz_nat in B.   (* [N4a] *)
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact (D NE)].
Qed.

Lemma izs_agree : forall c, izs I segs m L c -> agree_iv (il_S L) (il_S L + 112) m m' -> izs I segs m' L c.
Proof. intros c (p1 & p2 & dt & p3 & resv & H) AG. exists p1, p2, dt, p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.
Lemma izs_munch : forall W c, izs I segs m L c -> munch W m m' -> disjoint_from W (il_S L) 112 -> izs I segs m' L c.
Proof.
  intros W c H MU D. apply izs_agree; [exact H|]. destruct H as (p1 & p2 & dt & p3 & resv & H). pose proof (rw_cells_bound segs m _ _ H) as B. zlit_of_nat B.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma izq_agree : forall z, izq I segs m L z -> agree_iv (il_S L + 48) (il_S L + 48 + 64) m m' -> izq I segs m' L z.
Proof. intros z (dt & p3 & resv & H) AG. exists dt, p3, resv. apply (rw_cells_agree segs m); [exact H| exact AG]. Qed.

Definition iag_blocks : Prop := forall a, in_iblocks L s a -> m' (wa a) = m (wa a).

Lemma iag_blocks_iv : forall lo hi, iag_blocks -> (forall a, lo <= a < hi -> in_iblocks L s a) -> agree_iv lo hi m m'.
Proof. intros lo hi AB H a Ha. apply AB, H, Ha. Qed.

Lemma IST_agree : IST I segs m L s -> iag_blocks -> IST I segs m' L s.
Proof.
  intros [HA HT Hl Hw Hc Hwin Harr Hlay] AB.
  assert (G : forall lo hi, il_As L <= lo -> hi <= il_As L + 7176 -> agree_iv lo hi m m') by (intros lo hi H1 H2; apply iag_blocks_iv; [exact AB|]; intros a Ha; unfold in_iblocks; lia).
  constructor.
  - apply isA_agree; [assumption| apply G; lia].
  - apply isT_agree; [assumption| apply G; lia].
  - apply ilens_agree; [assumption| apply G; lia].
  - apply iwork_agree; [assumption| apply G; lia].
  - apply icodes_agree; [assumption| apply G; lia].
  - apply iwin_agree; [assumption|]. intros NE. apply iag_blocks_iv; [exact AB|]. intros a Ha. unfold in_iblocks. right. split; [exact NE| exact Ha].
  - assumption.
  - assumption.
Qed.

Lemma IREPq_agree : forall z, IREPq I segs m L s z -> iag_blocks -> agree_iv (il_S L + 48) (il_S L + 112) m m' -> IREPq I segs m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply izq_agree; [exact Z|]| apply IST_agree; assumption].
  eapply agree_iv_sub; [exact AS| lia| lia].
Qed.
Lemma IREP_agree : forall c, IREP I segs m L s c -> iag_blocks -> agree_iv (il_S L) (il_S L + 112) m m' -> IREP I segs m' L s c.
Proof. intros c [Z D] AB AS. split; [eapply izs_agree; eauto| apply IST_agree; assumption]. Qed.
End Frame.

Lemma in_ichunks : forall L s a, in_iblocks L s a -> exists p n, In (p, n) (ichunks L s) /\ p <= a < p + n.
Proof.
  intros L s a H. unfold in_iblocks in H. unfold ichunks.
  destruct H as [H|(NE & H)].
  - exists (il_As L), 7176. split; [apply in_or_app; right; left; reflexivity| exact H].
  - exists (il_Aw L), (iwsz s). destruct (is_window_blk s); [|exfalso; apply NE; reflexivity].   (* [N4a] *)
    split; [left; reflexivity| exact H].
Qed.
Lemma ichunks_in : forall L s p n, In (p, n) (ichunks L s) ->
  (p, n) = (il_As L, 7176) \/ (is_window_blk s <> None /\ (p, n) = (il_Aw L, iwsz s)).   (* [N4a] *)
Proof.
  intros L s p n H. unfold ichunks in H. destruct (is_window_blk s); cbn in H.
  - destruct H as [H|[H|[]]]; [right; split; [discriminate| symmetry; exact H]| left; symmetry; exact H].
  - destruct H as [H|[]]. left; symmetry; exact H.
Qed.
Lemma ichunks_state : forall L s, In (il_As L, 7176) (ichunks L s).
Proof. intros L s. unfold ichunks. apply in_or_app. right. left. reflexivity. Qed.
Lemma ichunks_window : forall L s, is_window_blk s <> None -> In (il_Aw L, iwsz s) (ichunks L s).   (* [N4a] *)
Proof. intros L s NE. unfold ichunks. destruct (is_window_blk s); [left; reflexivity| exfalso; apply NE; reflexivity]. Qed.

Lemma iag_blocks_of_pw : forall I (P : Z -> Prop) (m m' : mem) L s, ilay_okA I L s ->
  (forall a : word, P (bv_unsigned a) -> m' a = m a) -> (forall x, in_iblocks L s x -> P x) -> iag_blocks m m' L s.
Proof.
  intros I P m m' L s HL H HP a Ha. destruct HL as ((s1 & _ & s2 & _) & _ & _ & _ & _ & HW).
  apply H. unfold wa. rewrite unsigned_lit; [apply HP; exact Ha|].
  unfold in_iblocks in Ha. destruct Ha as [Ha|(NE & Ha)]; [lia|]. destruct (HW NE) as ((w1 & _ & w2 & _) & _). lia.
Qed.

Lemma ilayA_ranges : forall I L s, ilay_okA I L s ->
  (0 < il_As L /\ il_As L mod 16 = 0 /\ il_As L + 7176 <= 2^47)
  /\ (0 < il_S L /\ il_S L mod 8 = 0 /\ il_S L + 112 <= 2^47 /\ ii_top I <= il_S L)
  /\ (is_window_blk s <> None -> 0 < il_Aw L /\ il_Aw L mod 16 = 0 /\ il_Aw L + iwsz s <= 2^47).   (* [N4a] *)
Proof.
  intros I L s ((a1 & a2 & a3 & _) & f & _ & _ & _ & HW). split; [lia|]. split; [exact f|].
  intros NE. destruct (HW NE) as ((w1 & w2 & w3 & _) & _). lia.
Qed.

(* [N4a] the window size is the state's wbits now, so a state change keeps ilay_okA only with wbits kept too *)
Lemma ilay_okA_wb : forall I L s s', is_window_blk s' = is_window_blk s -> is_wbits s' = is_wbits s -> ilay_okA I L s -> ilay_okA I L s'.
Proof. intros I L s s' E EB H. unfold ilay_okA, iwsz in *. rewrite E, EB. exact H. Qed.

