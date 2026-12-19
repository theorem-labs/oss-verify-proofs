(*         2026-11-02 (HNE-2 plain P5, gzio; image-free): binv_saved on the twin (P4c's BSV, g-residue 21:01Z item 5).
   The model state has binv_saved (UI's third conjunct); the twin is SEQ to it. binv_saved reads the mode, hold, bits,
   wrap, flags, extra, have / nlen / ndist and, at CODELENS / LEN / DIST, the code tables at the hold's index: SEQ keeps
   the codes below is_next in every live mode, and the tables' tab_ok (sinv) bounds every index read below their extent.
   Loads no InflateInvKit (its Global Opaque tab_ok would block the table reads; as GzIL/TwinA). NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast
  InflateGarbBase InflateInv InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma zmask_ones : forall op, 0 <= op <= 15 -> zmask op = Z.ones op.
Proof.
  intros op H. unfold zmask, wrap32. rewrite Z.shiftl_1_l. change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia. rewrite Z.ones_equiv.
  assert (P1 : 0 < 2 ^ op) by (apply Z.pow_pos_nonneg; lia).
  assert (P2 : 2 ^ op <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in P2.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma land_ones_bound : forall a n, 0 <= n -> 0 <= Z.land a (Z.ones n) < 2 ^ n.
Proof. intros a n H. rewrite Z.land_ones by exact H. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

(** a link's second-level index lies below the table's extent *)
Lemma link_idx : forall e h ext, is_linkop (code_op e) = true -> code_val e + Z.shiftl 1 (code_op e) <= ext ->
  0 <= code_val e + Z.land (Z.shiftr h (code_bits e)) (zmask (code_op e)) < ext.
Proof.
  intros e h ext L B. unfold is_linkop in L. rewrite andb_true_iff, !Z.leb_le in L.
  rewrite Z.shiftl_1_l in B. rewrite zmask_ones by lia.
  pose proof (land_ones_bound (Z.shiftr h (code_bits e)) (code_op e) ltac:(lia)) as R.
  assert (V : 0 <= code_val e) by (unfold code_val; apply Z.land_nonneg; right; lia).
  lia.
Qed.

(** the two reads a hold makes of a table that is tab_ok below [ext] *)
Lemma cons2_ext : forall ty (rd1 rd2 : Z -> Z) root ext h, tab_ok ty rd1 root ext = true ->
  (forall i, 0 <= i < ext -> rd1 i = rd2 i) ->
  rd2 (Z.land h (Z.ones root)) = rd1 (Z.land h (Z.ones root))
  /\ (is_linkop (code_op (rd1 (Z.land h (Z.ones root)))) = true ->
      rd2 (code_val (rd1 (Z.land h (Z.ones root)))
           + Z.land (Z.shiftr h (code_bits (rd1 (Z.land h (Z.ones root))))) (zmask (code_op (rd1 (Z.land h (Z.ones root))))))
      = rd1 (code_val (rd1 (Z.land h (Z.ones root)))
           + Z.land (Z.shiftr h (code_bits (rd1 (Z.land h (Z.ones root))))) (zmask (code_op (rd1 (Z.land h (Z.ones root))))))).
Proof.
  intros ty rd1 rd2 root ext h T H. unfold tab_ok in T.
  rewrite !andb_true_iff, !Z.leb_le in T. destruct T as (((T1 & T2) & T3) & F). rewrite Z.shiftl_1_l in T3, F.
  pose proof (land_ones_bound h root ltac:(lia)) as B0.
  split; [symmetry; apply H; lia|].
  intros L. pose proof (forallb_zupto _ _ F (Z.land h (Z.ones root)) B0) as RO.
  cbv beta in RO. unfold root_ok in RO. cbv zeta in RO. rewrite L in RO.
  rewrite !andb_true_iff, !Z.leb_le in RO. destruct RO as ((((_ & _) & _) & V2) & _).
  symmetry. apply H. apply link_idx; [exact L| exact V2].
Qed.

(** a table's reads agree when the codes agree below its extent *)
Lemma cat_ext : forall (c1 c2 : arr) p ext nx, (forall i, 0 <= i < nx -> arr_get c2 i = arr_get c1 i) ->
  (match p with CDyn o => 0 <= o /\ o + ext <= nx | _ => True end) ->
  forall i, 0 <= i < ext -> cat c1 p i = cat c2 p i.
Proof.
  intros c1 c2 [o| |] ext nx H P i Hi; cbn [cat]; [| reflexivity | reflexivity].
  symmetry. apply H. lia.
Qed.

Lemma lcons_eq : forall s1 s2 h ty ext, is_lencode s2 = is_lencode s1 -> is_lenbits s2 = is_lenbits s1 ->
  tab_ok ty (cat (is_codes s1) (is_lencode s1)) (is_lenbits s1) ext = true ->
  (forall i, 0 <= i < ext -> cat (is_codes s1) (is_lencode s1) i = cat (is_codes s2) (is_lencode s1) i) ->
  lcons s2 h = lcons s1 h.
Proof.
  intros s1 s2 h ty ext Elc Elb T H. unfold lcons. cbv zeta. rewrite !code_at_cat. rewrite Elc, Elb.
  destruct (cons2_ext ty _ _ (is_lenbits s1) ext h T H) as (E0 & E1). rewrite E0.
  destruct (is_linkop (code_op (cat (is_codes s1) (is_lencode s1) (Z.land h (Z.ones (is_lenbits s1)))))) eqn:L;
    [rewrite (E1 eq_refl)|]; reflexivity.
Qed.

Lemma dcons_eq : forall s1 s2 h ty ext, is_distcode s2 = is_distcode s1 -> is_distbits s2 = is_distbits s1 ->
  tab_ok ty (cat (is_codes s1) (is_distcode s1)) (is_distbits s1) ext = true ->
  (forall i, 0 <= i < ext -> cat (is_codes s1) (is_distcode s1) i = cat (is_codes s2) (is_distcode s1) i) ->
  dcons s2 h = dcons s1 h.
Proof.
  intros s1 s2 h ty ext Edc Edb T H. unfold dcons. cbv zeta. rewrite !code_at_cat. rewrite Edc, Edb.
  destruct (cons2_ext ty _ _ (is_distbits s1) ext h T H) as (E0 & E1). rewrite E0.
  destruct (is_linkop (code_op (cat (is_codes s1) (is_distcode s1) (Z.land h (Z.ones (is_distbits s1)))))) eqn:L;
    [rewrite (E1 eq_refl)|]; reflexivity.
Qed.

Lemma ccons_eq : forall s1 s2 h ty ext, is_lencode s2 = is_lencode s1 -> is_lenbits s2 = is_lenbits s1 ->
  tab_ok ty (cat (is_codes s1) (is_lencode s1)) (is_lenbits s1) ext = true ->
  (forall i, 0 <= i < ext -> cat (is_codes s1) (is_lencode s1) i = cat (is_codes s2) (is_lencode s1) i) ->
  ccons s2 h = ccons s1 h.
Proof.
  intros s1 s2 h ty ext Elc Elb T H. unfold ccons. cbv zeta. rewrite !code_at_cat. rewrite Elc, Elb.
  destruct (cons2_ext ty _ _ (is_lenbits s1) ext h T H) as (E0 & _). rewrite E0. reflexivity.
Qed.

(** the fixed tables read no codes *)
Lemma lcons_fix : forall s1 s2 h, is_lencode s1 = CLenfix -> is_lencode s2 = is_lencode s1 -> is_lenbits s2 = is_lenbits s1 ->
  lcons s2 h = lcons s1 h.
Proof. intros s1 s2 h F Elc Elb. unfold lcons. rewrite Elc, Elb, F. reflexivity. Qed.
Lemma dcons_fix : forall s1 s2 h, is_distcode s1 = CDistfix -> is_distcode s2 = is_distcode s1 ->
  is_distbits s2 = is_distbits s1 -> dcons s2 h = dcons s1 h.
Proof. intros s1 s2 h F Edc Edb. unfold dcons. rewrite Edc, Edb, F. reflexivity. Qed.

(** ** binv_saved on the twin *)
Theorem binv_saved_SEQ : forall s1 s2, binv_saved s1 -> sinv s1 -> InflateIeq.SEQ s1 s2 -> binv_saved s2.
Proof.
  intros s1 s2 B SI SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ.
  destruct SQ as (EC & ECK & ELN & EOF & EWS & EEX & ELB & EDB & EDY & ALL & AWK & ACD & AWN & ELL & ECL & ECO & EWD
                  & WDW & ESY).
  unfold InflateIeq.icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold binv_saved in *. rewrite Ebits, Ehold, Emode. destruct B as [B|B]; [left; exact B| right].
  unfold sinv in SI. cbv zeta in SI.
  destruct SI as (_ & _ & _ & S4 & _ & S6 & _ & _ & _ & _ & _ & _ & _).
  revert B. unfold PEND.
  set (m := is_mode s1) in *.
  destruct (m =? HEAD) eqn:M1. { rewrite Ewrap. exact (fun x => x). }
  destruct ((m =? FLAGS) || (m =? TIME) || (m =? OS) || (m =? DICTID) || (m =? STORED)
            || (m =? CHECK) || (m =? LENGTH) || (m =? DONE) || (m =? BAD) || (m =? MEM) || (m =? SYNC)) eqn:M2.
  { exact (fun x => x). }
  destruct (m =? EXLEN) eqn:M3. { rewrite Eflags. exact (fun x => x). }
  destruct (m =? HCRC) eqn:M4. { rewrite Eflags. exact (fun x => x). }
  destruct (m =? TABLE) eqn:M5. { exact (fun x => x). }
  destruct (m =? CODELENS) eqn:M6.
  { apply Z.eqb_eq in M6.
    assert (LD : InflateIeq.live_dyn m = true) by (rewrite M6; reflexivity).
    assert (LB : InflateIeq.live_lenbits m = true) by (rewrite M6; reflexivity).
    assert (LC : InflateIeq.live_codes m = true) by (rewrite M6; reflexivity).
    destruct (EDY LD) as (E1 & E2 & E3 & E4). rewrite E2, E3, E4.
    destruct (S6 M6) as (_ & _ & _ & CT & _). unfold ctab_ok, ctab_okf in CT.
    destruct (is_lencode s1) as [o| |] eqn:ELC; [| discriminate CT| discriminate CT].
    destruct o as [|o|o]; [| discriminate CT| discriminate CT].
    rewrite andb_true_iff, Z.leb_le in CT. destruct CT as (CT & NX).
    rewrite (ccons_eq s1 s2 (is_hold s1) CODES (is_next s1)); [exact (fun x => x)| first [exact Elc | rewrite ELC; exact Elc]| exact (ELB LB)| |].
    - rewrite ELC. exact CT.
    - rewrite ELC. apply (cat_ext _ _ (CDyn 0) (is_next s1) (is_next s1) (ECO LC)). cbv beta iota. lia. }
  destruct (m =? LEN) eqn:M7.
  { apply Z.eqb_eq in M7.
    assert (CL : codes_live m = true) by (rewrite M7; reflexivity).
    assert (LC : InflateIeq.live_codes m = true) by (rewrite M7; reflexivity).
    assert (LB : InflateIeq.live_lenbits m = true) by (unfold InflateIeq.live_lenbits; rewrite CL; reflexivity).
    pose proof (S4 CL) as T. unfold tables_ok, tables_okf in T.
    destruct (is_lencode s1) as [o1| |] eqn:ELC, (is_distcode s1) as [o2| |] eqn:EDC; try discriminate T.
    - rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in T. destruct T as (((((T1 & T2) & T3) & T4) & T5) & T6).
      rewrite (lcons_eq s1 s2 (is_hold s1) LENS o2); [exact (fun x => x)| first [exact Elc | rewrite ELC; exact Elc]| exact (ELB LB)| |].
      + rewrite ELC. exact T5.
      + rewrite ELC. apply (cat_ext _ _ (CDyn o1) o2 (is_next s1) (ECO LC)). cbv beta iota. clear - T1 T2 T3. lia.
    - rewrite (lcons_fix s1 s2 (is_hold s1) ELC ltac:(first [exact Elc | rewrite ELC; exact Elc]) (ELB LB)). exact (fun x => x). }
  destruct (m =? DIST) eqn:M8.
  { apply Z.eqb_eq in M8.
    assert (CL : codes_live m = true) by (rewrite M8; reflexivity).
    assert (LC : InflateIeq.live_codes m = true) by (rewrite M8; reflexivity).
    assert (LB : InflateIeq.live_distbits m = true) by (unfold InflateIeq.live_distbits; exact CL).
    pose proof (S4 CL) as T. unfold tables_ok, tables_okf in T.
    destruct (is_lencode s1) as [o1| |] eqn:ELC, (is_distcode s1) as [o2| |] eqn:EDC; try discriminate T.
    - rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in T. destruct T as (((((T1 & T2) & T3) & T4) & T5) & T6).
      rewrite (dcons_eq s1 s2 (is_hold s1) DISTS (is_next s1 - o2)); [exact (fun x => x)| first [exact Edc | rewrite EDC; exact Edc]| exact (EDB LB)| |].
      + rewrite EDC. exact T6.
      + rewrite EDC. apply (cat_ext _ _ (CDyn o2) (is_next s1 - o2) (is_next s1) (ECO LC)). cbv beta iota. clear - T1 T2 T3. lia.
    - rewrite (dcons_fix s1 s2 (is_hold s1) EDC ltac:(first [exact Edc | rewrite EDC; exact Edc]) (EDB LB)). exact (fun x => x). }
  destruct ((m =? LENEXT) || (m =? DISTEXT)) eqn:M9.
  { rewrite (EEX M9). exact (fun x => x). }
  exact (fun x => x).
Qed.
