(* r2 edition (the rename map only) of tree T's D17b/DUA/Sp/A_j2pKb.v md5               *)
(*            (J2-P,           ): one reader for every byte J2-P needs at main's entry. [kbyte a] is the byte a
   literal-address fact gives (lit_find), else the image's own byte where an MImg fact says the start-up left the
   overlay None (and the segment is writable). [j_kcells] turns a cell list whose every byte [kbyte] knows into
   rw_cells; [kval] reads a word for the existential cells (flags, tids, guards). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Nodes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pShd A_j2pImg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition img_wr (a : Z) : bool :=
  match wview asegs (fun _ => None) (wa a) with Some _ => true | None => false end.

Definition kbyte (a : Z) : option Z :=
  match lit_find asan_mem_facts a with
  | Some z => Some z
  | None =>
      if existsb (mimg_covers a (a + 1)) asan_mem_facts && img_wr a
      then option_map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom asegs (wa a))
      else None
  end.

Definition kbytes_ok (A : Z) (bs : list byte) : bool :=
  forallb (fun i => match kbyte (A + Z.of_nat i) with
                    | Some z => Z.eqb z (bv_unsigned (nth i bs (Z_to_bv 8 0)))
                    | None => false end)
          (seq 0 (length bs)).

(** the bytes [A, A + n) as kbyte reads them (0 where it knows none) *)
Definition kbytes (A : Z) (n : nat) : list byte :=
  map (fun i => match kbyte (A + Z.of_nat i) with Some z => Z_to_bv 8 z | None => Z_to_bv 8 0 end) (seq 0 n).
Definition kval (A : Z) (n : nat) : Z := fold_right (fun b acc => bv_unsigned b + 256 * acc) 0 (kbytes A n).

Lemma kbytes_length : forall A n, length (kbytes A n) = n.
Proof. intros A n. unfold kbytes. rewrite length_map, length_seq. reflexivity. Qed.

(** a READ-only known byte: a fact's, else the image's where the overlay is None (any segment) *)
Definition rbyte (a : Z) : option Z :=
  match lit_find asan_mem_facts a with
  | Some z => Some z
  | None =>
      if existsb (mimg_covers a (a + 1)) asan_mem_facts
      then option_map bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom asegs (wa a))
      else None
  end.
Definition rbytes_ok (A : Z) (bs : list byte) : bool :=
  forallb (fun i => match rbyte (A + Z.of_nat i) with
                    | Some z => Z.eqb z (bv_unsigned (nth i bs (Z_to_bv 8 0)))
                    | None => false end)
          (seq 0 (length bs)).

(** a byte known writable: a fact gives it, or the image's writable segment where the overlay is None, or an MWr *)
Definition mwr1 (a : Z) (f : mfact) : bool :=
  match f with MWr (ZLit b) n => (b <=? a) && (a + 1 <=? b + n) | _ => false end.
Definition wbyte (a : Z) : bool :=
  match lit_find asan_mem_facts a with
  | Some _ => true
  | None => (existsb (mimg_covers a (a + 1)) asan_mem_facts && img_wr a) || existsb (mwr1 a) asan_mem_facts
  end.
Definition wbytes_ok (A n : Z) : bool := forallb (fun i => wbyte (A + Z.of_nat i)) (seq 0 (Z.to_nat n)).

Section JK.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma kbyte_sound : forall a z, 0 <= a < 2 ^ 64 -> kbyte a = Some z ->
    mrd asegs m (wa a) = Some (Z_to_bv 8 z) /\ wview asegs m (wa a) <> None.
  Proof.
    intros a z Ha H. unfold kbyte in H. destruct (lit_find asan_mem_facts a) as [z'|] eqn:E.
    - injection H as <-. exact (lit_find_sound asegs V m _ a z' (j_mfc en inp w V m mo J) E).
    - destruct (existsb (mimg_covers a (a + 1)) asan_mem_facts) eqn:C; [|discriminate].
      destruct (img_wr a) eqn:W; [|discriminate]. cbn [andb] in H.
      assert (HN : m (wa a) = None).
      { apply (j_img_none en inp w V m mo J a (a + 1) C). rewrite wa_unsigned by lia. lia. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom asegs (wa a)) as [b|] eqn:R; [|discriminate].
      cbn in H. injection H as <-. split.
      + unfold mrd. rewrite HN, R. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small.
        apply bv_unsigned_in_range.
      + unfold img_wr in W. unfold wview in W |- *. rewrite HN.
        destruct (find_segment _ _ 1) as [seg|]; [|discriminate].
        match goal with |- ?t <> None => destruct t end; [discriminate | discriminate W].
  Qed.

  Lemma j_kcells_bytes : forall A bs, kbytes_ok A bs = true -> 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
    rw_cells asegs m A [CB (length bs) bs].
  Proof.
    intros A bs HB H0 H1.
    assert (K : forall i, (i < length bs)%nat ->
                  mrd asegs m (wa (A + Z.of_nat i)) = nth_error bs i /\ wview asegs m (wa (A + Z.of_nat i)) <> None).
    { intros i Hi. unfold kbytes_ok in HB. rewrite forallb_forall in HB.
      specialize (HB i ltac:(apply in_seq; lia)).
      destruct (kbyte (A + Z.of_nat i)) as [z|] eqn:E; [|discriminate]. apply Z.eqb_eq in HB.
      destruct (kbyte_sound (A + Z.of_nat i) z ltac:(lia) E) as [K1 K2]. rewrite K1.
      rewrite (nth_error_nth' bs (Z_to_bv 8 0) Hi). split; [|exact K2]. f_equal. apply bv_eq.
      rewrite Z_to_bv_unsigned, HB. apply bv_wrap_small. apply bv_unsigned_in_range. }
    split; [split|].
    - cbn. split; [reflexivity| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
      intros i Hi. exact (proj1 (K i Hi)).
    - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
      intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia. exact (proj2 (K (Z.to_nat i) ltac:(lia))).
  Qed.

  Lemma j_kcells : forall A cs, cells_wf cs -> cells_size cs = length (cells_bytes cs) ->
    kbytes_ok A (cells_bytes cs) = true -> 0 <= A -> A + Z.of_nat (length (cells_bytes cs)) <= 2 ^ 64 ->
    rw_cells asegs m A cs.
  Proof.
    intros A cs WF SZ HB H0 H1.
    apply (rw_cells_recast asegs m A [CB (length (cells_bytes cs)) (cells_bytes cs)] cs).
    - exact (j_kcells_bytes A (cells_bytes cs) HB H0 H1).
    - exact WF.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact SZ.
  Qed.

  Lemma rbyte_sound : forall a z, 0 <= a < 2 ^ 64 -> rbyte a = Some z -> mrd asegs m (wa a) = Some (Z_to_bv 8 z).
  Proof.
    intros a z Ha H. unfold rbyte in H. destruct (lit_find asan_mem_facts a) as [z'|] eqn:E.
    - injection H as <-. exact (proj1 (lit_find_sound asegs V m _ a z' (j_mfc en inp w V m mo J) E)).
    - destruct (existsb (mimg_covers a (a + 1)) asan_mem_facts) eqn:C; [|discriminate].
      assert (HN : m (wa a) = None).
      { apply (j_img_none en inp w V m mo J a (a + 1) C). rewrite wa_unsigned by lia. lia. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom asegs (wa a)) as [b|] eqn:R; [|discriminate].
      cbn in H. injection H as <-.
      unfold mrd. rewrite HN, R. f_equal. apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small.
      apply bv_unsigned_in_range.
  Qed.

  Lemma j_rbytes : forall A bs, rbytes_ok A bs = true -> 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
    bytes_at asegs m A bs.
  Proof.
    intros A bs HB H0 H1. split; [lia|]. split; [lia|]. intros i Hi.
    unfold rbytes_ok in HB. rewrite forallb_forall in HB. specialize (HB i ltac:(apply in_seq; lia)).
    destruct (rbyte (A + Z.of_nat i)) as [z|] eqn:E; [|discriminate]. apply Z.eqb_eq in HB.
    rewrite (rbyte_sound (A + Z.of_nat i) z ltac:(lia) E). rewrite (nth_error_nth' bs (Z_to_bv 8 0) Hi).
    f_equal. apply bv_eq. rewrite Z_to_bv_unsigned, HB. apply bv_wrap_small. apply bv_unsigned_in_range.
  Qed.

  Lemma wbyte_sound : forall a, 0 <= a < 2 ^ 64 -> wbyte a = true -> wview asegs m (wa a) <> None.
  Proof.
    intros a Ha H. unfold wbyte in H. destruct (lit_find asan_mem_facts a) as [z|] eqn:E.
    - exact (proj2 (lit_find_sound asegs V m _ a z (j_mfc en inp w V m mo J) E)).
    - apply orb_prop in H as [H|H].
      + apply andb_prop in H as [C W].
        assert (HN : m (wa a) = None).
        { apply (j_img_none en inp w V m mo J a (a + 1) C). rewrite wa_unsigned by lia. lia. }
        unfold img_wr in W. unfold wview in W |- *. rewrite HN.
        destruct (find_segment _ _ 1) as [seg|]; [|discriminate].
        match goal with |- ?t <> None => destruct t end; [discriminate | discriminate W].
      + apply existsb_exists in H as (f & Hin & Hf).
        destruct f as [b w' v|b n|b w' v|b n|b n c|lo hi|b n|b n|b n]; cbn in Hf; try discriminate.
        destruct b as [b| | | | |]; try discriminate.
        apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
        pose proof (proj1 (Forall_forall _ _) (j_mfc en inp w V m mo J) _ Hin) as W. cbn [mfact_ok zv] in W.
        destruct W as (W1 & W2 & W3). specialize (W3 (a - b) ltac:(lia)).
        replace (b + (a - b)) with a in W3 by lia. exact W3.
  Qed.

  Lemma j_wbytes : forall A n, wbytes_ok A n = true -> 0 <= A -> 0 <= n -> A + n <= 2 ^ 64 -> wr_at asegs m A n.
  Proof.
    intros A n HB H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
    unfold wbytes_ok in HB. rewrite forallb_forall in HB.
    specialize (HB (Z.to_nat i) ltac:(apply in_seq; lia)). replace (A + Z.of_nat (Z.to_nat i)) with (A + i) in HB by lia.
    exact (wbyte_sound (A + i) ltac:(lia) HB).
  Qed.
End JK.

(** the tactic: a goal [rw_cells _ m A cs] with every byte known *)
Ltac jk en inp w V m mo J :=
  apply (j_kcells en inp w V m mo J);
  [ cbn; repeat split; exact I | vm_compute; reflexivity | vm_compute; reflexivity
  | vm_compute; intro; discriminate | vm_compute; intro; discriminate ].

(** a literal-argument memory predicate, by its shape *)
Ltac jauto en inp w V m mo J :=
  lazymatch goal with
  | |- rw_cells _ _ _ _ => jk en inp w V m mo J
  | |- bytes_at _ _ _ _ => apply (j_rbytes en inp w V m mo J);
                           [vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate]
  | |- u8ro _ _ _ _ => unfold u8ro; apply (j_rbytes en inp w V m mo J);
                       [vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate]
  | |- wr_at _ _ _ _ => apply (j_wbytes en inp w V m mo J);
                        [vm_compute; reflexivity | vm_compute; intro; discriminate | vm_compute; intro; discriminate
                        | vm_compute; intro; discriminate]
  end.
