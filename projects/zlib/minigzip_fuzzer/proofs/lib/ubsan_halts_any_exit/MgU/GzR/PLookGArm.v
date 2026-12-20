(** * MgU.GzR.PLookGArm — gz_look's GZIP and COPY arms on a file of any content, minigzip's UBSan image MU at
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    zlib 1.4

    MgU copy (      , 2026-11-12): a three-way merge of the plain 1.4 GzR/PLookGArm of union u6 (             S1,
    2026-11-12, a re-walk of        's 1.3.1 text) with what        's 1.3.1 MgU copy changed (H-ubsan U5 (a),
    2026-11-04): MU's imports and segments ([MgU.GzR.RLookG]), and next_in's range [0 < ni < 2 ^ 63] at the magic
    test (UBSan checks the pointer before each byte read).

    What 1.4's gz_look does at the start with auto-detect once gz_avail left avail_in >= 1 (with avail_in >= 4, or no
    stall): [glk_arms] is that tail of [GzRead.gz_look] (gzread.c 1.4 l.153-177); [plg_magic] proves it from
    [MgU.GzR.RLookG]'s 1.4 segments at the magic test, with inflateReset ([GzReadCallsG.ireset_spec]) and memcpy
    ([MgU.P.F_memcpy.memcpy_spec]).  The handles the two arms return are [gzip_of] (the four bytes 31 139 8 <32:
    direct 0, junk 0, how GZIP) and [copy_of] (how COPY; 1.4 leaves direct as it was, and has no trailing-garbage arm
    here: that is gz_decomp's now).  [MgU.GzR.PLookG] composes these with the entry, the allocation, gz_avail and the
    inflateReset arms ([LookKit14.reset_of]).  [rel_hd], [noz] and their lemmas are [MgU.GzR.LookKit14]'s. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLook.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import PAvail.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLookG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import LookKit14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Byte ranges ([GzR.PRead]'s [pr_*], copied: PRead is not in this file's cone). *)
Lemma plg_bytes_sub : forall (m : mem) a (l : list byte) off k,
  bytes_at usegs m a l -> 0 <= off -> 0 <= k -> off + k <= Z.of_nat (length l) ->
  bytes_at usegs m (a + off) (firstn (Z.to_nat k) (skipn (Z.to_nat off) l)).
Proof.
  intros m a l off k H Ho Hk Hl.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Z.of_nat (Nat.min (Z.to_nat off) (length l))) with off in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn (Z.to_nat off) l)) in H. apply bytes_at_app in H. exact (proj1 H).
Qed.

Lemma plg_wr_at_split : forall (m : mem) a n k, wr_at usegs m a n -> 0 <= k <= n ->
  wr_at usegs m a k /\ wr_at usegs m (a + k) (n - k).
Proof.
  intros m a n k (H0 & H1 & H) Hk. split.
  - split; [lia|]. split; [lia|]. intros i Hi. apply H. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (a + k + i) with (a + (k + i)) by lia. apply H. lia.
Qed.

Lemma plg_u8arr_split : forall (m : mem) a (l : list byte) k, u8arr usegs m a l -> 0 <= k <= Z.of_nat (length l) ->
  rw_cells usegs m a [CB (Z.to_nat k) (firstn (Z.to_nat k) l)] /\ u8arr usegs m (a + k) (skipn (Z.to_nat k) l).
Proof.
  intros m a l k [Hb Hw] Hk.
  rewrite <- (firstn_skipn (Z.to_nat k) l) in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb1 Hb2].
  rewrite length_firstn in Hb2. replace (Z.of_nat (Nat.min (Z.to_nat k) (length l))) with k in Hb2 by lia.
  destruct (plg_wr_at_split m a _ k Hw Hk) as [Hw1 Hw2].
  split.
  - replace (Z.to_nat k) with (length (firstn (Z.to_nat k) l)) at 1 by (rewrite length_firstn; lia).
    apply rw_cells_of_u8arr. split; [exact Hb1|]. rewrite length_firstn. replace (Z.of_nat _) with k by lia.
    exact Hw1.
  - split; [exact Hb2|]. rewrite length_skipn. replace (Z.of_nat (length l - Z.to_nat k)) with (Z.of_nat (length l) - k)
      by lia. exact Hw2.
Qed.

Lemma plg_wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 -> wr_at usegs m a n1 -> wr_at usegs m (a + n1) n2 ->
  wr_at usegs m a (n1 + n2).
Proof.
  intros m a n1 n2 H1 H2 (Ha & Hb & Hc) (Ha' & Hb' & Hc'). split; [lia|]. split; [lia|].
  intros i Hi. destruct (Z_lt_le_dec i n1) as [L|L]; [apply Hc; lia|].
  replace (a + i) with (a + n1 + (i - n1)) by lia. apply Hc'. lia.
Qed.

Lemma plg_u8arr_app : forall (m : mem) a (l1 l2 : list byte), u8arr usegs m a l1 ->
  u8arr usegs m (a + Z.of_nat (length l1)) l2 -> u8arr usegs m a (l1 ++ l2).
Proof.
  intros m a l1 l2 [B1 W1] [B2 W2]. split.
  - apply bytes_at_app. split; assumption.
  - rewrite length_app, Nat2Z.inj_add. apply plg_wr_at_app; [lia| lia| exact W1| exact W2].
Qed.

(** A disequality and a disjunction lia does not see (lia case-splits every one in its context). *)
Definition plg_nz (x : Z) : Prop := x <> 0.
Definition plg_or (P Q : Prop) : Prop := P \/ Q.

(** gz_look's frame back to stack ([GzR.PLook.pl_frame_stk]). *)
Lemma plg_frame_stk : forall m lo sp j r1 r2 r3,
  stk usegs m lo (sp + -32) -> rw_cells usegs m (sp + -32) [CB 8 j; C8 r1; C8 r2; C8 r3] -> lo <= sp + -32 ->
  stk usegs m (sp - 32) sp.
Proof.
  intros m lo sp j r1 r2 r3 H1 H2 H3. pose proof (stk_release usegs m lo _ _ H1 H2 H3) as S.
  cbn [cells_size csize Nat.add] in S. replace (sp + -32 + Z.of_nat 32) with sp in S by lia.
  destruct (stk_split usegs m lo (sp - 32) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.

Section Arms.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** gz_look's tail at the start with auto-detect, once the header bytes may be in: [GzRead.gz_look] (1.4) after
    gz_avail's 0 with input pending.  O1: gzip only if the first four bytes are 31 139 8 (<32). *)
Definition glk_magic (g2 : G) : bool :=
  (s_ain (g_strm g2) >? 3) && (lget (in_avail g2) 0 =? 31) && (lget (in_avail g2) 1 =? 139)
  && (lget (in_avail g2) 2 =? 8) && (lget (in_avail g2) 3 <? 32).

Definition glk_arms (g2 : G) : @M St (G * Z) :=
  let ib := in_avail g2 in
  if (s_ain (g_strm g2) >? 3) && (lget ib 0 =? 31) && (lget ib 1 =? 139) && (lget ib 2 =? 8)
     && (lget ib 3 <? 32) then
    match s_z (g_strm g2) with
    | ZInf is => gret gops (set_direct 0 (set_junk 0 (set_how GZIP (set_z (ZInf (gi_reset gops is)) g2))), 0)
    | _ => gunr gops
    end
  else
    let g3 := set_have (s_ain (g_strm g2)) (set_outb (lput (b_data (g_out g2)) 0 ib) (set_xnext 0 g2)) in
    gret gops (set_how COPY (set_ain 0 g3), 0).

(** The handles the two arms return. *)
Definition gzip_of (g2 : G) (i : IS) : G := set_direct 0 (set_junk 0 (set_how GZIP (set_z (ZInf i) g2))).
(** [copy_of] is one record (the model's five nested updates, [copy_eq]): with the nested form, the kernel took
    minutes to check conversions against [g2]'s own fields.  1.4 leaves direct (and junk) as they were. *)
Definition copy_of (g : G) : G :=
  mkGz (g_self g) (mkX (s_ain (g_strm g)) 0 (x_pos (g_x g))) (g_mode g) (g_fd g) (g_path g) (g_size g) (g_want g)
       (g_in g) (mkBuf (b_ptr (g_out g)) (lput (b_data (g_out g)) 0 (in_avail g))) (g_direct g) (g_junk g) COPY
       (g_again g) (g_start g) (g_eof g) (g_past g) (g_level g) (g_strategy g) (g_reset g) (g_skip g) (g_seek g)
       (g_err g) (g_msg g)
       (mkStrm (s_src (g_strm g)) 0 (s_nout (g_strm g)) (s_aout (g_strm g)) (s_z (g_strm g))).

Lemma copy_eq : forall g2 : G,
  set_how COPY (set_ain 0 (set_have (s_ain (g_strm g2))
    (set_outb (lput (b_data (g_out g2)) 0 (in_avail g2)) (set_xnext 0 g2)))) = copy_of g2.
Proof. intros g2. reflexivity. Qed.

Lemma plg_gret : forall {X} (a : X) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros X a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A pure callee's contract read as a machine fact ([MgU.GzR.PAvailG.pag_call_ret]). *)
Lemma plg_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

Lemma plg_arms_gzip : forall (g2 : G) i s Q ms,
  3 < s_ain (g_strm g2) -> lget (in_avail g2) 0 = 31 -> lget (in_avail g2) 1 = 139 -> lget (in_avail g2) 2 = 8 ->
  lget (in_avail g2) 3 < 32 -> s_z (g_strm g2) = ZInf i ->
  evt usegs (Q (gzip_of g2 (gi_reset gops i), 0) s) ms -> implM usegs (glk_arms g2) s Q ms.
Proof.
  intros g2 i s Q ms H1 H2 H3 H4 H5 Hz H. unfold glk_arms. cbv zeta.
  replace (s_ain (g_strm g2) >? 3) with true by (symmetry; apply Z.gtb_lt; lia).
  rewrite H2, H3, H4.
  replace (lget (in_avail g2) 3 <? 32) with true by (symmetry; apply Z.ltb_lt; exact H5).
  cbn [andb Z.eqb Pos.eqb]. rewrite Hz. apply plg_gret. exact H.
Qed.

Lemma plg_arms_copy : forall (g2 : G) s Q ms,
  glk_magic g2 = false ->
  evt usegs (Q (copy_of g2, 0) s) ms -> implM usegs (glk_arms g2) s Q ms.
Proof.
  intros g2 s Q ms H1 H. unfold glk_arms. cbv zeta. unfold glk_magic in H1. rewrite H1.
  rewrite copy_eq. apply plg_gret. exact H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles                                                               *)
(* ------------------------------------------------------------------------- *)

Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation own := (owned dblocks iblocks).

Ltac plg_rec g :=
  destruct g as [gself [gxh gxn gxp] gmode gfd gpath gsize gwant [gip gid] [gop god] gdirect gjunk ghow gagain gstart
                 geof gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [gzip_of copy_of set_z set_size set_src set_ain set_out set_in set_strm set_direct set_junk set_how set_have
       set_eof set_xnext set_x set_outb g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how
       g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm s_src s_ain s_nout
       s_aout s_z b_ptr b_data x_have x_next x_pos in_avail] in *.

Lemma own_gzip : forall (g2 : G) i i', s_z (g_strm g2) = ZInf i -> iblocks i' = iblocks i ->
  own (Some (gzip_of g2 i')) = own (Some g2).
Proof.
  intros g2 i i' Hz Hb. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs. plg_rec g2. subst gz.
  rewrite Hb. reflexivity.
Qed.

Lemma own_copy : forall g2 : G, zlen (in_avail g2) <= zlen (b_data (g_out g2)) ->
  own (Some (copy_of g2)) = own (Some g2).
Proof.
  intros g2 H. cbn [owned]. unfold gz_allocs, gz_owned, buf_allocs.
  change (b_data (g_out (copy_of g2))) with (lput (b_data (g_out g2)) 0 (in_avail g2)).
  rewrite GzComp.lput_len by lia. reflexivity.
Qed.

Lemma ok_gzip : forall (g2 : G) i, gz_ok g2 -> g_mode g2 = GZ_READ -> gz_ok (gzip_of g2 i).
Proof.
  intros g2 i H Hm. unfold gz_ok, out_live, in_int in *. plg_rec g2. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - unfold GZIP. lia.
  - intros [Hs _]. apply H23. split; [exact Hs| left; reflexivity].
Qed.

Lemma ok_copy : forall g2 : G, gz_ok g2 -> g_mode g2 = GZ_READ -> g_size g2 <> 0 ->
  zlen (in_avail g2) = s_ain (g_strm g2) -> s_ain (g_strm g2) <= g_size g2 ->
  gz_ok (copy_of g2).
Proof.
  intros g2 H Hm Hs Hl Ha. unfold gz_ok, out_live, in_int in *. plg_rec g2. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  pose proof (H23 (conj Hs (or_introl eq_refl))) as Eo. rewrite Z.eqb_refl in Eo. cbv iota in Eo.
  refine (conj _ (conj _ (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - lia.
  - unfold COPY. lia.
  - lia.
  - intros _. rewrite Z.eqb_refl. cbv iota. rewrite GzComp.lput_len by lia. exact Eo.
Qed.

Lemma plg_Forall_firstn : forall {T} (P : T -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof.
  intros T P n. induction n as [|n IH]; intros l H; [constructor|]. destruct l as [|x l]; [constructor|].
  inversion H; subst. cbn [firstn]. constructor; [assumption| apply IH; assumption].
Qed.

Lemma plg_Forall_skipn : forall {T} (P : T -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros T P n. induction n as [|n IH]; intros l H; [exact H|]. destruct l as [|x l]; [constructor|].
  inversion H; subst. cbn [skipn]. apply IH; assumption.
Qed.

(** The invariant [er_rd] after each arm (1.4: twenty clauses; junk 0 after the header, again as it was). *)
Lemma er_gzip : forall (g2 : G) i, er_rd g2 -> g_mode g2 = GZ_READ -> g_size g2 <> 0 -> er_rd (gzip_of g2 i).
Proof.
  intros g2 i H Hm Hs _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                      & H19 & H20).
  clear H. plg_rec g2.
  refine (conj (or_intror (or_intror eq_refl)) (conj _ (conj _ (conj (or_intror (or_introl eq_refl)) (conj H5 (conj _
         (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj _ (conj _ (conj H15 (conj H16 (conj H17
         (conj _ (conj (or_intror (or_introl eq_refl)) H20))))))))))))))))))).
  - unfold COPY, GZIP. intros E. discriminate E.
  - intros _. split; [reflexivity| exists i; reflexivity].
  - intros E. exfalso. exact (Hs E).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists i. reflexivity.
  - intros E. destruct (H18 E) as (E1 & E2 & _). exact (conj E1 (conj E2 eq_refl)).
Qed.

(** The fields after each arm, on an explicit record (the kernel then checks syntactic equalities only). *)
Lemma fields_gzip : forall (g2 : G) i inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g2 inp outp nxt start skip ni no how eof past rst ao -> g_mode g2 = GZ_READ ->
  gz_fields addr (gzip_of g2 i) inp outp nxt start skip ni no GZIP eof past rst ao.
Proof.
  intros g2 i inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm.
  unfold out_live, comp_live in *. plg_rec g2. subst gmode.
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj F7 (conj _ _)))))))).
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  - (* 1.4: a read handle's next_in is not pinned *)
    intros Hw. exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

Lemma fields_copy : forall (g2 : G) inp outp nxt start skip ni no how eof past rst ao po,
  gz_fields addr g2 inp outp nxt start skip ni no how eof past rst ao -> g_mode g2 = GZ_READ ->
  b_ptr (g_out g2) = Some po -> outp = addr po ->
  gz_fields addr (copy_of g2) inp outp outp start skip ni no COPY eof past rst ao.
Proof.
  intros g2 inp outp nxt start skip ni no how eof past rst ao po (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm Ep Eo.
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj _ (conj _ _)))))))).
  - intros _. exists po. split; [exact Ep| exact Eo].
  - intros _ _. cbn. lia.
  - intros Hm'. destruct (F4 Hm') as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - intros (_ & Hw & _). exfalso. cbn in Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  - intros Hw. exfalso. cbn in Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

(** The pending input is bytes ([er_rd]'s range on [in]). *)
Lemma er_avail_rng : forall g2 : G, er_rd g2 -> g_mode g2 = GZ_READ -> Forall (fun c => 0 <= c < 256) (in_avail g2).
Proof.
  intros g2 H Hm. destruct (H Hm) as (_ & _ & _ & _ & _ & _ & H7 & _ & _ & _ & _ & _ & _ & _ & _ & _ & H17 & _).
  destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [E|E].
  - unfold in_avail, lsub. rewrite E. destruct (s_src (g_strm g2)); cbn [Z.to_nat firstn]; constructor.
  - destruct (H7 E) as (off & Es & _). unfold in_avail, lsub. rewrite Es.
    apply plg_Forall_firstn. apply plg_Forall_skipn. exact H17.
Qed.

(** 1.4's COPY arm leaves direct as it was (er_rd's clause 2 at 1.4 says no more than clause 4). *)
Lemma er_copy : forall g2 : G, er_rd g2 -> g_mode g2 = GZ_READ -> g_size g2 <> 0 ->
  zlen (in_avail g2) = s_ain (g_strm g2) -> s_ain (g_strm g2) <= g_size g2 -> s_ain (g_strm g2) <> 0 ->
  er_rd (copy_of g2).
Proof.
  intros g2 H Hm Hs Hl Ha Ha0 _. pose proof (er_avail_rng g2 H Hm) as Hib.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                      & H19 & H20).
  clear H. plg_rec g2.
  refine (conj (or_intror (or_introl eq_refl)) (conj (fun _ => H4) (conj _ (conj H4 (conj H5
         (conj _ (conj _ (conj _ (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15
         (conj _ (conj H17 (conj _ (conj H19 H20))))))))))))))))))).
  - unfold COPY, GZIP. intros E. discriminate E.
  - intros E. exfalso. exact (Hs E).
  - intros E. exfalso. exact (E eq_refl).
  - intros _. lia.
  - unfold lput. apply Forall_app. split; [apply plg_Forall_firstn; exact H16|].
    apply Forall_app. split; [exact Hib| apply plg_Forall_skipn; exact H16].
  - intros E. exfalso. destruct (H18 E) as (_ & E2 & _). exact (Ha0 E2).
Qed.


(* ------------------------------------------------------------------------- *)
(* The relation after head writes                                            *)
(* ------------------------------------------------------------------------- *)

Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [LookKit14.rel_hd] at this section's parameters. *)
Local Notation rel_hd' := (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame).

(* ------------------------------------------------------------------------- *)
(* [out] apart from the rest                                                 *)
(* ------------------------------------------------------------------------- *)

(** What a live read handle owns besides its block and [out]. *)
Definition rest_out (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g ++ z_allocs dblocks iblocks g.

Lemma ivs_disjoint_mid : forall L1 b L2, ivs_disjoint (L1 ++ b :: L2) ->
  Forall (fun iv => snd iv <= fst b \/ snd b <= fst iv) (L1 ++ L2).
Proof.
  induction L1 as [|a L1 IH]; intros b L2 H; cbn [app ivs_disjoint] in *.
  - destruct H as [H _]. eapply Forall_impl; [|exact H]. intros iv Hiv. cbv beta in *. lia.
  - destruct H as [Ha H]. constructor.
    + rewrite Forall_forall in Ha. specialize (Ha b ltac:(apply in_or_app; right; left; reflexivity)). lia.
    + apply IH. exact H.
Qed.

(** [out], the state block and the rest of what the handle owns are pairwise apart. *)
Lemma rest_out_sep : forall (g : G) po, g_size g <> 0 -> b_ptr (g_out g) = Some po ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => (snd iv <= addr po \/ addr po + zlen (b_data (g_out g)) <= fst iv)
                    /\ (snd iv <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= fst iv))
         (fp_of addr (rest_out g))
  /\ (addr po + zlen (b_data (g_out g)) <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= addr po).
Proof.
  intros g po Hs Ep H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (Eo : buf_allocs (g_out g) = [(po, zlen (b_data (g_out g)))]) by (unfold buf_allocs; rewrite Ep; reflexivity).
  rewrite Eo in H.
  set (L1 := fp_of addr (buf_allocs (g_in g))) in *.
  set (L2 := fp_of addr ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g ++ z_allocs dblocks iblocks g)).
  assert (EL : fp_of addr ((buf_allocs (g_in g) ++ [(po, zlen (b_data (g_out g)))])
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g)
               = L1 ++ (addr po, addr po + zlen (b_data (g_out g))) :: L2).
  { unfold L1, L2, fp_of, msg_allocs. rewrite <- app_assoc. rewrite map_app. reflexivity. }
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
           :: fp_of addr ((buf_allocs (g_in g) ++ [(po, zlen (b_data (g_out g)))])
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g))) in H.
  rewrite EL in H. cbn [ivs_disjoint fst snd] in H. destruct H as [Hself H].
  pose proof (ivs_disjoint_mid _ _ _ H) as Hout. cbn [fst snd] in Hout.
  assert (ER : fp_of addr (rest_out g) = L1 ++ L2).
  { unfold rest_out, L1, L2, fp_of. rewrite map_app. reflexivity. }
  rewrite ER. apply Forall_app in Hself. destruct Hself as [Hs1 Hs2]. inversion Hs2 as [|? ? Hso Hs3]; subst.
  cbn [fst snd] in Hso.
  split; [|lia].
  rewrite Forall_forall in Hout |- *. intros iv Hiv. split; [apply Hout; exact Hiv|].
  apply in_app_or in Hiv. rewrite Forall_forall in Hs1, Hs3. destruct Hiv as [Hiv|Hiv].
  - pose proof (Hs1 iv Hiv). lia.
  - pose proof (Hs3 iv Hiv). lia.
Qed.

(** The x.next store and memcpy's write into [out] miss what the handle owns besides [out]. *)
Lemma rest_out_away : forall (g : G) po n, g_size g <> 0 -> b_ptr (g_out g) = Some po ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) -> 0 <= n <= zlen (b_data (g_out g)) ->
  Forall (fun iv => disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (addr po, addr po + n)]
                      (fst iv) (snd iv - fst iv)) (fp_of addr (rest_out g))
  /\ disjoint_from [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM); (addr po, addr po + n)]
       (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB)
  /\ (addr po + zlen (b_data (g_out g)) <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= addr po).
Proof.
  intros g po n Hs Ep H Hn. destruct (rest_out_sep g po Hs Ep H) as [HF Hso].
  split; [|split; [| exact Hso]].
  - eapply Forall_impl; [|exact HF]. intros [x y] [H1 H2]. cbn [fst snd] in H1, H2 |- *. cbn [disjoint_from].
    unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. split; [lia| split; [lia| exact I]].
  - cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE in *.
    split; [lia| split; [lia| exact I]].
Qed.

Lemma in_rest_out_in : forall (g : G) pi, b_ptr (g_in g) = Some pi ->
  In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (rest_out g)).
Proof.
  intros g pi E. apply (in_fp addr (rest_out g) (pi, zlen (b_data (g_in g)))). unfold rest_out, buf_allocs. rewrite E.
  left. reflexivity.
Qed.

Lemma in_rest_out_path : forall g : G,
  In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (rest_out g)).
Proof.
  intros g. apply (in_fp addr (rest_out g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold rest_out.
  apply in_or_app. right. left. reflexivity.
Qed.

Lemma in_rest_out_msg : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  In (addr p, addr p + (zlen bs + 1)) (fp_of addr (rest_out g)).
Proof.
  intros g p bs E. apply (in_fp addr (rest_out g) (p, zlen bs + 1)). unfold rest_out, msg_allocs. rewrite E.
  apply in_or_app. right. right. left. reflexivity.
Qed.

Lemma in_rest_out_z : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) ->
  In (addr (fst pn), addr (fst pn) + snd pn) (fp_of addr (rest_out g)).
Proof.
  intros g pn H. apply in_fp. unfold rest_out. apply in_or_app. right. right. apply in_or_app. right. exact H.
Qed.

(** The handle with memcpy's bytes in [out] (x.next and the head not yet updated). *)
Definition outb_of (g2 : G) : G := set_outb (lput (b_data (g_out g2)) 0 (in_avail g2)) g2.

Lemma fp_outb : forall g2 : G, zlen (in_avail g2) <= zlen (b_data (g_out g2)) ->
  gz_fp addr dblocks iblocks (outb_of g2) = gz_fp addr dblocks iblocks g2.
Proof.
  intros g2 H. unfold gz_fp, gz_allocs, gz_owned, buf_allocs.
  change (b_data (g_out (outb_of g2))) with (lput (b_data (g_out g2)) 0 (in_avail g2)).
  rewrite GzComp.lput_len by lia. reflexivity.
Qed.

Lemma disj2_l : forall a b c d x n, disjoint_from [(a, b); (c, d)] x n -> disjoint_from [(a, b)] x n.
Proof. intros a b c d x n H. cbn [disjoint_from] in *. tauto. Qed.

Lemma disj2_r : forall a b c d x n, disjoint_from [(a, b); (c, d)] x n -> disjoint_from [(c, d)] x n.
Proof. intros a b c d x n H. cbn [disjoint_from] in *. tauto. Qed.


(** The bytes of [l], one by one. *)
Lemma plg_nth_bytes : forall (l : list Z) k, (k < length l)%nat -> nth_error (gz_bytes l) k = Some (Z_to_bv 8 (nth k l 0)).
Proof. intros l k H. unfold gz_bytes. rewrite nth_error_map. rewrite (nth_error_nth' l 0 H). reflexivity. Qed.

(** [MgU.GzR.PAvailG.pag_nth_sub]. *)
Lemma plg_nth_sub : forall (d : list Z) off n j, 0 <= off -> 0 <= n -> off + n <= zlen d -> 0 <= j < n ->
  nth_error (gz_bytes d) (Z.to_nat (off + j)) = nth_error (gz_bytes (lsub d off n)) (Z.to_nat j).
Proof.
  intros d off n j H0 H1 H2 Hj. unfold gz_bytes, lsub. rewrite !nth_error_map, nth_error_firstn.
  replace (Z.to_nat j <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite nth_error_skipn. rewrite Z2Nat.inj_add by lia. reflexivity.
Qed.

(** The [j]-th pending byte, as gz_look's [lbu] reads it. *)
Lemma plg_avail_byte : forall (g2 : G) (m : mem) inp off j,
  u8arr usegs m inp (gz_bytes (b_data (g_in g2))) -> s_src (g_strm g2) = SrcIn off -> 0 <= off ->
  0 <= j < s_ain (g_strm g2) -> off + s_ain (g_strm g2) <= zlen (b_data (g_in g2)) ->
  ov_read_bytes usegs m (wa (inp + off + j)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) j)].
Proof.
  intros g2 m inp off j U Es H0 Hj Hl.
  apply (u8arr_read usegs m inp (gz_bytes (b_data (g_in g2))) (off + j)); [exact U| | lia| unfold wa; f_equal; lia].
  rewrite (plg_nth_sub _ off (s_ain (g_strm g2)) j) by lia.
  replace (lsub (b_data (g_in g2)) off (s_ain (g_strm g2))) with (in_avail g2) by (unfold in_avail; rewrite Es; reflexivity).
  apply plg_nth_bytes. unfold in_avail, lsub. rewrite Es. rewrite length_firstn, length_skipn. unfold zlen in Hl. lia.
Qed.

(** [out] after memcpy wrote [ib] at its front. *)
Lemma plg_out_after : forall (m1 m' : mem) outp (outd ib : list Z),
  u8arr usegs m1 outp (gz_bytes outd) -> zlen ib <= zlen outd ->
  munch [(outp, outp + zlen ib)] m1 m' -> wmono usegs m1 m' ->
  rw_cells usegs m' outp [CB (Z.to_nat (zlen ib)) (gz_bytes ib)] ->
  u8arr usegs m' outp (gz_bytes (lput outd 0 ib)).
Proof.
  intros m1 m' outp outd ib U Hl MU WM C.
  assert (Hl' : 0 <= zlen ib <= Z.of_nat (length (gz_bytes outd))).
  { unfold gz_bytes. rewrite length_map. unfold zlen in *. lia. }
  destruct (plg_u8arr_split m1 outp (gz_bytes outd) (zlen ib) U Hl') as [_ Hrest].
  unfold lput. replace (Z.to_nat 0) with O by reflexivity. rewrite firstn_O, app_nil_l, Nat.add_0_l.
  unfold gz_bytes at 1. rewrite map_app. apply plg_u8arr_app.
  - exact (u8arr_of_rw_cells usegs m' outp _ _ C).
  - fold (gz_bytes ib). replace (outp + Z.of_nat (length (gz_bytes ib))) with (outp + zlen ib)
      by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
    replace (map (Z_to_bv 8) (skipn (length ib) outd)) with (skipn (Z.to_nat (zlen ib)) (gz_bytes outd))
      by (unfold gz_bytes, zlen; rewrite skipn_map, Nat2Z.id; reflexivity).
    eapply u8arr_transport; [exact Hrest| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* The machine                                                               *)
(* ------------------------------------------------------------------------- *)

Variable stack_of : gz_fn -> Z.
Variable reset_stack : Z.
Hypothesis Hsl : 64 <= stack_of FGz_look.
Hypothesis Hsr : 32 + reset_stack <= stack_of FGz_look.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_file : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_file s fd -> rd_file s' fd.
Hypothesis IRESET : ireset_spec usegs gops reset_stack addr zri i_tin i_tout iblocks env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rposG := (rd_posG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : G * Z => own (Some (fst r))) (rposG g A)).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma plg_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma plg_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite plg_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** Writes inside the state block are the handle's own. *)
Lemma plg_sub_self : forall (g2 : G) a b, addr (g_self g2) = A -> A <= a -> b <= A + GZ_STATE_SIZE ->
  sub_fp [(a, b)] (fp_of addr (own (Some g2))).
Proof.
  intros g2 a b E Ha Hb x Hx. cbn [outside]. split; [|exact I].
  pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g2)) as H. rewrite E in H. lia.
Qed.

(** gz_look's return with [r] from inside its frame at [m]: the frame popped, the writes since [m] the handle's own. *)
Lemma plg_ret : forall (g2 g' : G) (s : St) (m m3 : mem) (j : list byte) (W : list (Z * Z)) (r : Z)
    (w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 : word) (F : bvmap 5 word) (fc : bv 32),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  munch W m m3 -> wmono usegs m m3 -> mem_inv usegs m3 -> sub_fp W (fp_of addr (own (Some g2))) ->
  own (Some g') = own (Some g2) ->
  rposG g A (g', r) s m3 (wz r) ->
  frm0 fc ->
  Q (g', r) s (MS (mkR ra sp gp tp w0 w1 w2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                  F (ret_pc ra) fc None m3 (seg_rom usegs)).
Proof.
  intros g2 g' s m m3 j W r w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F fc FR Henv Hfr MU WM MI HW Eown Hpos Hfc.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite plg_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (plg_frame_stk m lo (bv_unsigned sp) j s1 s0 ra STK FR ltac:(lia)) as STKt.
  pose proof (Lpop c s m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite plg_sp'; lia)
                ltac:(rewrite plg_sp'; exact STKt)) as Henv4.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g2))) m m3).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m3 _ sp tp lo Henv4 MU' WM MI) as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eown; exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|].
  split; [apply keeps_nil| exact Hpos].
Qed.

Lemma plg_lget_rng : forall (l : list Z) k, Forall (fun c => 0 <= c < 256) l -> 0 <= lget l k < 256.
Proof.
  intros l k H. unfold lget. destruct (nth_in_or_default (Z.to_nat k) l 0) as [Hin|Hdef].
  - rewrite Forall_forall in H. exact (H _ Hin).
  - rewrite Hdef. lia.
Qed.

Lemma plg_bv8_small : forall x, 0 <= x < 256 -> bv_unsigned (Z_to_bv 8 x) = x.
Proof.
  intros x H. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact H.
Qed.

(** The four header bytes at next_in, as gz_look's [lbu]s read them. *)
Lemma plg_magic_bytes : forall (g2 : G) (m : mem) inp off ni,
  u8arr usegs m inp (gz_bytes (b_data (g_in g2))) -> s_src (g_strm g2) = SrcIn off -> 0 <= off -> ni = inp + off ->
  4 <= s_ain (g_strm g2) -> off + s_ain (g_strm g2) <= zlen (b_data (g_in g2)) ->
  ov_read_bytes usegs m (wa ni) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 0)]
  /\ ov_read_bytes usegs m (wa (ni + 1)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 1)]
  /\ ov_read_bytes usegs m (wa (ni + 2)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 2)]
  /\ ov_read_bytes usegs m (wa (ni + 3)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 3)].
Proof.
  intros g2 m inp off ni U Es H0 Eni H4 Hl.
  split; [replace (wa ni) with (wa (inp + off + 0)) by (rewrite Eni; f_equal; lia);
          apply (plg_avail_byte g2 m inp off 0); [exact U| exact Es| lia| lia| exact Hl]|].
  split; [replace (wa (ni + 1)) with (wa (inp + off + 1)) by (rewrite Eni; f_equal; lia);
          apply (plg_avail_byte g2 m inp off 1); [exact U| exact Es| lia| lia| exact Hl]|].
  split; [replace (wa (ni + 2)) with (wa (inp + off + 2)) by (rewrite Eni; f_equal; lia);
          apply (plg_avail_byte g2 m inp off 2); [exact U| exact Es| lia| lia| exact Hl]|].
  replace (wa (ni + 3)) with (wa (inp + off + 3)) by (rewrite Eni; f_equal; lia).
  apply (plg_avail_byte g2 m inp off 3); [exact U| exact Es| lia| lia| exact Hl].
Qed.

(** No gzip magic in the model is no gzip magic in the bytes. *)
Lemma plg_nomagic : forall g2 : G, Forall (fun c => 0 <= c < 256) (in_avail g2) -> glk_magic g2 = false ->
  4 <= s_ain (g_strm g2) ->
  ~ (bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 0)) = 31 /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 1)) = 139
     /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 2)) = 8 /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 3)) < 32).
Proof.
  intros g2 Hib Hmg H4. rewrite !plg_bv8_small by (apply plg_lget_rng; exact Hib).
  intros (E0 & E1 & E2 & E3). unfold glk_magic in Hmg. rewrite E0, E1, E2 in Hmg.
  replace (s_ain (g_strm g2) >? 3) with true in Hmg by (symmetry; apply Z.gtb_lt; lia).
  replace (lget (in_avail g2) 3 <? 32) with true in Hmg by (symmetry; apply Z.ltb_lt; exact E3).
  cbv in Hmg. discriminate Hmg.
Qed.

(** The COPY arm (no gzip magic), from the magic test: x.next = out, memcpy(out, next_in, avail_in), the head
    (1.4: how = COPY, x.have = avail_in, avail_in = 0; direct is left). *)
Lemma plg_copy : forall (g2 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g2) ->
  g_mode g2 = GZ_READ -> gz_erG (Some g2) -> rd_okG rd_file (Some g2) s -> same_posG g g2 -> g_size g2 <> 0 ->
  glk_magic g2 = false -> 1 <= s_ain (g_strm g2) -> frm0 fc ->
  evt usegs (Q (copy_of g2, 0) s)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz (s_ain (g_strm g2)))
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs)).
Proof.
  intros g2 s m F fc ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm2 Her2 Hrok2 Hpos2 Hsz2 Hmg
         Ha1 Hfc.
  laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g2 eq_refl) as [Hgok [HA0 HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite plg_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g2))) with (gz_fp addr dblocks iblocks g2) in Hbelow.
  pose proof (er_avail_rng g2 (Her2 g2 eq_refl) Hm2) as Hibr.
  pose proof (Her2 g2 eq_refl Hm2) as Er2.
  destruct Er2 as (_ & _ & _ & _ & _ & _ & Hsrc & _ & Hsize & Hwant & _).
  destruct (Hsrc ltac:(lia)) as (off & Esrc & Hoff0 & Hoffn).
  assert (Hsz30 : 0 < g_size g2 < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  (* lia case-splits every disjunction and disequality in the context: keep only Hso's below *)
  clear Hsize Hwant Hsrc.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain & _ & _ & Hinl &
                      Houtl & _).
  assert (Hol : out_live g2) by (split; [exact Hsz2| left; exact Hm2]).
  pose proof (Hinl Hsz2) as Einl. pose proof (Houtl Hol) as Eoutl.
  rewrite Hm2, Z.eqb_refl in Einl, Eoutl. cbv iota in Einl, Eoutl.
  replace (1 * g_size g2) with (g_size g2) in Einl by lia.
  pose proof Hfields as Hfields0.
  destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F1 Hsz2) as (pi & Epi & Einp). destruct (F2 Hol) as (po & Epo & Eoutp).
  pose proof (F7 ltac:(lia)) as Eni. rewrite Esrc in Eni.
  pose proof Hmem as Hmem0.
  destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsgm).
  pose proof (Hin Hsz2) as Uin. pose proof (Hout Hol) as Uout.
  (* the footprint *)
  assert (Hout_fp : In (outp, outp + 2 * g_size g2) (gz_fp addr dblocks iblocks g2)).
  { rewrite Eoutp, <- Eoutl. apply in_gzfp_owned.
    apply (in_fp addr (gz_owned dblocks iblocks g2) (po, zlen (b_data (g_out g2)))). apply in_owned_out; assumption. }
  assert (Hin_fp : In (inp, inp + g_size g2) (gz_fp addr dblocks iblocks g2)).
  { rewrite Einp, <- Einl. apply in_gzfp_owned.
    apply (in_fp addr (gz_owned dblocks iblocks g2) (pi, zlen (b_data (g_in g2)))). apply in_owned_in; assumption. }
  pose proof (proj1 (Forall_forall _ _) Hbelow _ Hout_fp) as Hob. cbn [snd] in Hob.
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_fp) as Hor. cbn [fst snd] in Hor.
  pose proof (proj1 (Forall_forall _ _) Hbelow _ Hin_fp) as Hib. cbn [snd] in Hib.
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hin_fp) as Hir. cbn [fst snd] in Hir.
  assert (Hai : s_ain (g_strm g2) <= g_size g2) by lia.
  destruct (rest_out_away g2 po (s_ain (g_strm g2)) Hsz2 Epo Hdisj ltac:(lia)) as (HFa & Hpriv & Hso).
  rewrite <- Hfile, <- Eoutp in HFa, Hpriv. rewrite <- Hfile, <- Eoutp, Eoutl in Hso.
  pose proof (proj1 (Forall_forall _ _) HFa _ (in_rest_out_in g2 pi Epi)) as Din.
  cbn [fst snd] in Din. rewrite <- Einp, Einl in Din. replace (inp + g_size g2 - inp) with (g_size g2) in Din by lia.
  assert (Dsrc1 : disjoint_from [(A, A + GZ_OFF_STRM)] (inp + off) (s_ain (g_strm g2))).
  { eapply disj_sub; [exact (disj2_l _ _ _ _ _ _ Din)| lia| lia| lia]. }
  assert (Dmc : plg_or (inp + off + s_ain (g_strm g2) <= outp) (outp + s_ain (g_strm g2) <= inp + off)).
  { pose proof (disj2_r _ _ _ _ _ _ Din) as D. clear - D Hoffn Hoff0. unfold plg_or. cbn [disjoint_from] in D. lia. }
  assert (Hnz : plg_nz (g_size g2)) by exact Hsz2.
  assert (Eavl : zlen (in_avail g2) = s_ain (g_strm g2)).
  { unfold in_avail. rewrite Esrc. unfold lsub, zlen. rewrite length_firstn, length_skipn. unfold zlen in Einl. lia. }
  (* the header bytes: read only when avail_in >= 4, and then not a gzip header *)
  assert (HB : 4 <= s_ain (g_strm g2) ->
               ov_read_bytes usegs m (wa ni) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 0)]
               /\ ov_read_bytes usegs m (wa (ni + 1)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 1)]
               /\ ov_read_bytes usegs m (wa (ni + 2)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 2)]
               /\ ov_read_bytes usegs m (wa (ni + 3)) 1 = Some [Z_to_bv 8 (lget (in_avail g2) 3)]
               /\ ~ (bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 0)) = 31
                     /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 1)) = 139
                     /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 2)) = 8
                     /\ bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 3)) < 32)).
  { intros H4.
    destruct (plg_magic_bytes g2 m inp off ni Uin Esrc Hoff0 Eni H4 ltac:(lia)) as (R0 & R1 & R2 & R3).
    split; [exact R0|]. split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
    exact (plg_nomagic g2 Hibr Hmg H4). }
  clear Hsz2 Hmem0 Hmg Hibr.
  (* the head as RLook's cells (junk and again as words) *)
  pose proof (glk_hd_of g2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm2 Hhead) as GH.
  (* x.next = out, then memcpy's call *)
  eapply evt_cut.
  { eapply glkg_nogzip with (A := A) (lo := lo) (j := j) (ni := ni) (ai := s_ain (g_strm g2))
      (b0 := Z_to_bv 8 (lget (in_avail g2) 0)) (b1 := Z_to_bv 8 (lget (in_avail g2) 1))
      (b2 := Z_to_bv 8 (lget (in_avail g2) 2)) (b3 := Z_to_bv 8 (lget (in_avail g2) 3))
      (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FR | exact STK | exact GH | exact Hzs | exact HB | exact MI | exact HAlo | lia]. }
  clear HB.
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ea0 & Ea1 & Ea2) & [j1 FR1] & STK1 & [GH1 ZS1] & MU1 & WM1 & MI1).
  subst b0 b1 b2.
  assert (Uout1 : u8arr usegs m1 outp (gz_bytes (b_data (g_out g2)))).
  { eapply u8arr_transport; [exact Uout| exact MU1| exact WM1|]. unfold gz_bytes. rewrite length_map.
    fold (zlen (b_data (g_out g2))). rewrite Eoutl. cbn [disjoint_from]. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *.
    split; [lia| exact I]. }
  assert (Hsrcb : bytes_at usegs m1 ni (gz_bytes (in_avail g2))).
  { unfold in_avail. rewrite Esrc. unfold lsub, gz_bytes. rewrite <- firstn_map, <- skipn_map. rewrite Eni.
    eapply bytes_at_transport; [| exact MU1|].
    - apply plg_bytes_sub; [exact (proj1 Uin)| lia| lia|]. rewrite length_map. unfold zlen in Einl. lia.
    - rewrite length_firstn, length_skipn, length_map.
      replace (Z.of_nat (Nat.min (Z.to_nat (s_ain (g_strm g2))) (length (b_data (g_in g2)) - Z.to_nat off)))
        with (s_ain (g_strm g2)) by (unfold zlen in Einl; lia).
      exact Dsrc1. }
  destruct (plg_u8arr_split m1 outp _ (s_ain (g_strm g2)) Uout1) as [Hdst _].
  { unfold gz_bytes. rewrite length_map. unfold zlen in Eoutl. lia. }
  unfold GLK_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (in_avail g2))
      (junk := firstn (Z.to_nat (s_ain (g_strm g2))) (gz_bytes (b_data (g_out g2)))).
    - rewrite unsigned_lit by lia. exact Hsrcb.
    - rewrite unsigned_lit by lia. unfold gz_bytes. rewrite length_map. unfold zlen in Eavl. lia.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. rewrite Eni. exact Dmc.
    - exact MI1. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & mc & -> & MUc & WMc & MIc & Hc & _).
  rewrite ret_pc_even by (unfold PC_GLK_MCPY; lia).
  rewrite !unsigned_lit in MUc, Hc by lia.
  (* the stack, the head and the stream head across memcpy *)
  assert (FRc : rw_cells usegs mc (bv_unsigned sp + -32) [CB 8 j1; C8 s1; C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR1| exact MUc| exact WMc|]. cbn [disjoint_from cells_size csize Nat.add].
    split; [lia| exact I]. }
  assert (STKc : stk usegs mc lo (bv_unsigned sp + -32)).
  { eapply stk_transport_disjoint; [exact STK1| exact MUc| exact WMc|]. cbn [disjoint_from]. split; [lia| exact I]. }
  lazymatch type of GH1 with rw_cells _ _ _ ?cs => assert (GHc : rw_cells usegs mc A cs) end.
  { eapply rw_cells_transport; [exact GH1| exact MUc| exact WMc|].
    unfold glk_hd. cbn [cells_size csize Nat.add disjoint_from]. unfold GZ_STATE_SIZE in Hso.
    split; [lia| exact I]. }
  lazymatch type of ZS1 with rw_cells _ _ ?za ?cs => assert (ZSc : rw_cells usegs mc za cs) end.
  { eapply rw_cells_transport; [exact ZS1| exact MUc| exact WMc|]. rewrite zs_head_size. cbn [disjoint_from].
    unfold GZ_STATE_SIZE, ZSTREAM_PUB in *. split; [lia| exact I]. }
  eapply evt_mono.
  { eapply glkg_copy_ret with (A := A) (lo := lo) (j := j1) (ni := ni) (ai := s_ain (g_strm g2))
      (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FRc | exact STKc | exact GHc | exact ZSc | exact MIc | exact HAlo | lia]. }
  intros ms3 Hret. unfold glk_ret in Hret.
  destruct Hret as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & _ & [GH3 ZS3]).
  (* what was written since the magic test: the state block and [out] *)
  assert (MUt : munch [(A, A + GZ_STATE_SIZE); (outp, outp + 2 * g_size g2)] m m3).
  { eapply munch_trans; [eapply munch_trans|].
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *.
      split; [lia| exact I].
    - eapply munch_weaken; [|exact MUc]. intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I].
    - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *.
      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  eapply plg_ret with (g2 := g2) (W := [(A, A + GZ_STATE_SIZE); (outp, outp + 2 * g_size g2)]);
    [exact FR| exact Henv| exact Hfr| exact MUt| exact (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WM1 WMc) WM3)
    | exact MI3| | apply own_copy; lia| | exact Hfc].
  { intros x Hx. cbn [outside]. split.
    - pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g2)) as H. rewrite <- Hfile in H. lia.
    - split; [| exact I]. pose proof (outside_in _ _ _ _ Hx Hout_fp) as H. lia. }
  unfold rd_posG, rd_resG, rd_afterG. cbn [fst snd].
  split; [|split].
  2: { exact Hpos2. }
  2: { unfold look_resG. cbn [fst snd]. split; [intros _; exact Hnz| intros E; discriminate E]. }
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm2|].
  split; [|split].
  2: { intros g0 E. injection E as <-.
       apply er_copy; [exact (Her2 g2 eq_refl)| exact Hm2| exact Hnz| exact Eavl| lia| lia]. }
  2: { intros g0 E _. injection E as <-. exact (Hrok2 g2 eq_refl Hm2). }
  split; [split; [exact Hfile|]|].
  2: { intros g0 E. injection E as <-. exact (conj (ok_copy g2 Hgok Hm2 Hnz Eavl ltac:(lia)) (conj HA0 HA63)). }
  (* the handle at mc with memcpy's bytes in [out], then the head writes *)
  assert (MUa : munch [(A, A + GZ_OFF_STRM); (outp, outp + s_ain (g_strm g2))] m mc).
  { eapply munch_trans.
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. split; [lia| exact I].
    - eapply munch_weaken; [|exact MUc]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  pose proof (wmono_trans _ _ _ _ WM1 WMc) as WMa.
  assert (Hmemc : gz_mem usegs addr dblocks iblocks mc (outb_of g2) inp outp ni).
  { split; [|split; [|split; [|split]]].
    - intros _. change (u8arr usegs mc inp (gz_bytes (b_data (g_in g2)))).
      eapply u8arr_transport; [exact Uin| exact MUa| exact WMa|]. unfold gz_bytes. rewrite length_map.
      fold (zlen (b_data (g_in g2))). rewrite Einl. exact Din.
    - intros _. change (u8arr usegs mc outp (gz_bytes (lput (b_data (g_out g2)) 0 (in_avail g2)))).
      eapply plg_out_after; [exact Uout1| lia| rewrite Eavl; exact MUc| exact WMc| rewrite Eavl; exact Hc].
    - intros _. change (s_src (g_strm (outb_of g2))) with (s_src (g_strm g2)). rewrite Esrc.
      change (0 <= off /\ off + s_ain (g_strm g2) <= zlen (b_data (g_in g2))). lia.
    - change (u8arr usegs mc (addr (fst (g_path g2))) (gz_bytes (snd (g_path g2) ++ [0]))).
      eapply u8arr_transport; [exact Hpath| exact MUa| exact WMa|].
      pose proof (proj1 (Forall_forall _ _) HFa _ (in_rest_out_path g2)) as D. cbn [fst snd] in D.
      unfold gz_bytes. rewrite length_map. fold (zlen (snd (g_path g2) ++ [0])). rewrite zlen_app1.
      replace (addr (fst (g_path g2)) + (zlen (snd (g_path g2)) + 1) - addr (fst (g_path g2)))
        with (zlen (snd (g_path g2)) + 1) in D by lia. exact D.
    - intros p bs Em. change (g_msg g2 = Some (p, bs)) in Em.
      eapply u8arr_transport; [exact (Hmsgm p bs Em)| exact MUa| exact WMa|].
      pose proof (proj1 (Forall_forall _ _) HFa _ (in_rest_out_msg g2 p bs Em)) as D. cbn [fst snd] in D.
      unfold gz_bytes. rewrite length_map. fold (zlen (bs ++ [0])). rewrite zlen_app1.
      replace (addr p + (zlen bs + 1) - addr p) with (zlen bs + 1) in D by lia. exact D. }
  assert (Hzc : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout mc (addr (g_self g2) + GZ_OFF_STRM) (copy_of g2) ti to).
  { rewrite <- Hfile. unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (copy_of g2))) with (s_z (g_strm g2)).
    change (gz_live (copy_of g2)) with (gz_live g2).
    assert (Hzs_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g2)) ->
              Forall (fun iv => disjoint_from [(A, A + GZ_OFF_STRM); (outp, outp + s_ain (g_strm g2))]
                                  (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as (pn & <- & Hpn). exact (proj1 (Forall_forall _ _) HFa _ (in_rest_out_z g2 pn (Hl pn Hpn))). }
    destruct (s_z (g_strm g2)) as [|d|i] eqn:Ezz.
    - destruct Hz as [jz Hjz]. exists jz. eapply rw_cells_transport; [exact Hjz| exact MUa| exact WMa|].
      cbn [cells_size csize]. change (Z.of_nat 64) with (ZSTREAM_SIZE - ZSTREAM_PUB). exact Hpriv.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact MUa| exact WMa| exact Hpriv|].
      apply Hzs_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact MUa| exact WMa| exact Hpriv|].
      apply Hzs_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Hfile.
  assert (Efpc : gz_fp addr dblocks iblocks (outb_of g2) = gz_fp addr dblocks iblocks g2) by (apply fp_outb; lia).
  eapply (rel_hd' mc m3 (outb_of g2) (copy_of g2) outp inp outp start skip ni no ti to COPY eof past rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao).
  (* B1 *) - exact Hfields0.
  (* B2 *) - exact Hmemc.
  (* B3 *) - exact Hzc.
  (* B4 *) - rewrite Efpc. exact Hdisj.
  (* B5 *) - rewrite Efpc. exact Hrng.
  (* B6 *) - unfold hz_iv. change (g_self (outb_of g2)) with (g_self g2). rewrite <- Hfile. exact MU3.
  (* B7 *) - exact WM3.
  (* B8 *) - change (g_self (outb_of g2)) with (g_self g2). rewrite <- Hfile.
             apply (glk_hd_to (copy_of g2)); [exact Hm2| exact L16| exact GH3].
  (* B9 *) - change (g_self (outb_of g2)) with (g_self g2). rewrite <- Hfile. exact ZS3.
  (* B10 *) - exact (fields_copy g2 inp outp nxt start skip ni no how eof past rst ao po Hfields0 Hm2 Epo Eoutp).
  (* B11 *) - left. reflexivity.
  (* B12 *) - reflexivity.
  (* B13 *) - reflexivity.
  (* B14 *) - reflexivity.
  (* B15 *) - reflexivity.
  (* B16 *) - reflexivity.
  (* B17 *) - reflexivity.
  (* B18 *) - reflexivity.
  (* B19 *) - exact Hm2.
  (* B20 *) - exact Hm2.
Qed.

(** The GZIP arm (the bytes 31, 139, 8, <32 at next_in), from the magic test: inflateReset(&strm), direct = 0,
    junk = 0, how = GZIP. *)
Lemma plg_gzip : forall (g2 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g2) ->
  g_mode g2 = GZ_READ -> gz_erG (Some g2) -> rd_okG rd_file (Some g2) s -> same_posG g g2 -> g_size g2 <> 0 ->
  s_z (g_strm g2) = ZInf i -> 4 <= s_ain (g_strm g2) ->
  lget (in_avail g2) 0 = 31 -> lget (in_avail g2) 1 = 139 -> lget (in_avail g2) 2 = 8 -> lget (in_avail g2) 3 < 32 ->
  frm0 fc ->
  evt usegs (Q (gzip_of g2 (gi_reset gops i), 0) s)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz (s_ain (g_strm g2)))
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs)).
Proof.
  intros g2 i s m F fc ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm2 Her2 Hrok2 Hpos2 Hsz2 Hz2 Ha2
         E31 E139 E8 E32 Hfc.
  laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g2 eq_refl) as [Hgok [HA0 HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite plg_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (er_avail_rng g2 (Her2 g2 eq_refl) Hm2) as Hibr.
  pose proof (Her2 g2 eq_refl Hm2) as Er2.
  destruct Er2 as (_ & _ & _ & _ & _ & _ & Hsrc & _ & Hsize & Hwant & _).
  destruct (Hsrc ltac:(lia)) as (off & Esrc & Hoff0 & Hoffn).
  assert (Hsz30 : 0 < g_size g2 < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  assert (Hsrc' : s_ain (g_strm g2) <> 0 -> exists off', s_src (g_strm g2) = SrcIn off') by (intros _; exists off; exact Esrc).
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  clear Hsrc Hsize Hwant.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hain & _ & _ & Hinl & _).
  pose proof (Hinl Hsz2) as Einl. rewrite Hm2, Z.eqb_refl in Einl. cbv iota in Einl.
  replace (1 * g_size g2) with (g_size g2) in Einl by lia.
  pose proof Hfields as (F1 & _ & _ & _ & _ & _ & F7 & _).
  destruct (F1 Hsz2) as (pi & Epi & Einp).
  pose proof (F7 ltac:(lia)) as Eni. rewrite Esrc in Eni.
  pose proof Hmem as (Hin & _ & _ & _ & _).
  pose proof (Hin Hsz2) as Uin.
  unfold gz_zstate in Hz. rewrite Hz2 in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  (* the magic bytes *)
  destruct (plg_magic_bytes g2 m inp off ni Uin Esrc Hoff0 Eni Ha2 ltac:(lia)) as (RD0 & RD1 & RD2 & RD3).
  assert (B0 : bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 0)) = 31) by (rewrite E31; reflexivity).
  assert (B1 : bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 1)) = 139) by (rewrite E139; reflexivity).
  assert (B2 : bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 2)) = 8) by (rewrite E8; reflexivity).
  assert (B3 : bv_unsigned (Z_to_bv 8 (lget (in_avail g2) 3)) < 32)
    by (rewrite plg_bv8_small by (apply plg_lget_rng; exact Hibr); exact E32).
  assert (HNI : 0 < ni < 2 ^ 63).
  { assert (Hin_o : In (inp, inp + zlen (b_data (g_in g2))) (gz_fp addr dblocks iblocks g2)).
    { rewrite Einp. apply in_gzfp_owned. apply (in_fp addr _ (pi, zlen (b_data (g_in g2)))).
      apply in_owned_in; [exact Hsz2| exact Epi]. }
    pose proof (proj1 (Forall_forall _ _) Hrng _ Hin_o) as Hr. cbn [fst snd] in Hr. rewrite Eni. unfold zlen in *. lia. }
  eapply evt_cut.
  { eapply glkg_gzip with (A := A) (ni := ni) (ai := s_ain (g_strm g2))
      (b0 := Z_to_bv 8 (lget (in_avail g2) 0)) (b1 := Z_to_bv 8 (lget (in_avail g2) 1))
      (b2 := Z_to_bv 8 (lget (in_avail g2) 2)) (b3 := Z_to_bv 8 (lget (in_avail g2) 3));
      first [exact Hzs | exact RD0 | exact RD1 | exact RD2 | exact RD3 | exact B0 | exact B1 | exact B2 | exact B3
            | exact MI | exact HAlo | exact HNI | lia]. }
  intros ms1 Hat. unfold glk_call0 in Hat.
  destruct Hat as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  (* inflateReset(&strm) *)
  pose (O := (g_self g2, GZ_STATE_SIZE) :: noz g2).
  assert (Eown : own (Some g2) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz2.
    replace (g_size g2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz2).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g2 Hsz2 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz2 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g2)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (bv_unsigned sp + -32)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  pose proof (IRESET O (A + GZ_OFF_STRM) ni (s_ain (g_strm g2)) no ao i p1 p2 Kx Hdk Hoi
                ltac:(unfold GZ_OFF_STRM; lia)) as IC.
  unfold call_contract in IC.
  eapply evt_cut.
  { apply (plg_call_ret (gi_reset gops i)).
    change (wz GLK_IRESET) with (wz GZC_INFLATERESET).
    eapply IC; [rewrite <- Eown; exact Henv| | rewrite plg_sp'; lia| exact plg_sp_mod| exact Hfc].
    cbv beta. split; [exact Hzs|]. split; [exact Hzri|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx]. }
  intros ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  rewrite ret_pc_even by (unfold PC_GLK_MRESET; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr2| rewrite plg_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite plg_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (GH2 : rw_cells usegs m2 A
             (gz_head (x_have (g_x g2)) nxt (x_pos (g_x g2)) (g_mode g2) (g_fd g2) (addr (fst (g_path g2)))
                (g_size g2) (g_want g2) inp outp (g_direct g2) how start eof past (g_level g2) (g_strategy g2) rst skip
                (g_seek g2) (g_err g2) (msg_addr addr g2) (pad0_14 g2 pad0) pad1)).
  { eapply pa_keeps_cells; [exact Hhead| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  pose proof (glk_hd_of g2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm2 GH2) as GG2.
  (* direct = 0 and junk = 0 (one store), how = GZIP; the return *)
  eapply evt_mono.
  { eapply glkg_gzip_ret with (A := A) (lo := lo) (j := j);
      first [exact FR2 | exact STK2 | exact GG2 | exact MI2 | exact HAlo | lia]. }
  intros ms3 Hret. unfold glk_ret in Hret.
  destruct Hret as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & _ & GH3).
  set (g' := gzip_of g2 (gi_reset gops i)).
  eapply plg_ret with (g2 := g2) (W := [(A, A + GZ_OFF_STRM)]);
    [exact FR2| exact Henv2| | exact MU3| exact WM3| exact MI3| | exact (own_gzip g2 i (gi_reset gops i) Hz2 Hib)| |
     exact Hfc2].
  { pose proof (Lmono c s s m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite plg_sp'; lia) (fun x H => H))
      as Fr2.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2). }
  { apply (plg_sub_self g2); [symmetry; exact Hfile| lia| unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]. }
  unfold rd_posG, rd_resG, rd_afterG. cbn [fst snd].
  split; [|split].
  2: { exact Hpos2. }
  2: { unfold look_resG. cbn [fst snd]. split; [intros _; exact Hsz2| intros E; discriminate E]. }
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm2|].
  split; [|split].
  2: { intros g0 E. injection E as <-. apply er_gzip; [exact (Her2 g2 eq_refl)| exact Hm2| exact Hsz2]. }
  2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok2 g2 eq_refl Hm2)). }
  split; [split; [exact Hfile|]|].
  2: { intros g0 E. injection E as <-. exact (conj (ok_gzip g2 (gi_reset gops i) Hgok Hm2) (conj HA0 HA63)). }
  rewrite Hfile.
  assert (Hmem2 : gz_mem usegs addr dblocks iblocks m2 g2 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz2| exact Hsrc'| exact Hk2|].
    intros iv Hiv. unfold Kx. right. exact Hiv. }
  eapply (rel_hd' m2 m3 g2 g' nxt inp outp start skip ni no
            (i_tin (gi_reset gops i)) (i_tout (gi_reset gops i)) GZIP eof past rst ao pad0 pad1 p1' p2');
    [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
    | reflexivity| reflexivity| | reflexivity| exact Hm2| exact Hm2].
  - unfold gz_zstate, g', gzip_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
    rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
  - eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx. cbn [outside] in Hx |- *.
    unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
  - rewrite <- Hfile. apply (glk_hd_to g'); [exact Hm2| exact L16| exact GH3].
  - rewrite <- Hfile. eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
    rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - exact (fields_gzip g2 (gi_reset gops i) inp outp nxt start skip ni no how eof past rst ao Hfields Hm2).
  - right. split; reflexivity.
  - unfold z_allocs, g', gzip_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz2. exact Hib.
Qed.

(** From the magic test (avail_in >= 1): the GZIP arm, or the COPY arm. *)
Lemma plg_magic : forall (g2 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g2) ->
  g_mode g2 = GZ_READ -> gz_erG (Some g2) -> rd_okG rd_file (Some g2) s -> same_posG g g2 -> g_size g2 <> 0 ->
  1 <= s_ain (g_strm g2) -> frm0 fc ->
  implM usegs (glk_arms g2) s Q
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz (s_ain (g_strm g2)))
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom usegs)).
Proof.
  intros g2 s m F fc ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm2 Her2 Hrok2 Hpos2 Hsz2 Ha1
         Hfc.
  destruct (glk_magic g2) eqn:Hmg.
  - (* the four bytes are a gzip header *)
    unfold glk_magic in Hmg.
    apply andb_prop in Hmg. destruct Hmg as [Hmg E3]. apply andb_prop in Hmg. destruct Hmg as [Hmg E2].
    apply andb_prop in Hmg. destruct Hmg as [Hmg E1]. apply andb_prop in Hmg. destruct Hmg as [E4 E0].
    apply Z.gtb_lt in E4. apply Z.eqb_eq in E0. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. apply Z.ltb_lt in E3.
    pose proof (Her2 g2 eq_refl Hm2) as Er2.
    destruct Er2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hz1 & _).
    destruct (Hz1 Hsz2) as (i & Hzi).
    apply (plg_arms_gzip g2 i); [lia| exact E0| exact E1| exact E2| exact E3| exact Hzi|].
    exact (plg_gzip g2 i s m F fc ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm2 Her2 Hrok2 Hpos2
             Hsz2 Hzi ltac:(lia) E0 E1 E2 E3 Hfc).
  - apply plg_arms_copy; [exact Hmg|].
    exact (plg_copy g2 s m F fc ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm2 Her2 Hrok2 Hpos2 Hsz2
             Hmg Ha1 Hfc).
Qed.


End Paths.

End Arms.
