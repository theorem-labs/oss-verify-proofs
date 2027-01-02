(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import PrimString PrimInt63.
From Stdlib Require Uint63.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP GzRheapLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

 

 
Definition chunkU (seg : Segment) : PrimString.string :=
  match seg_bytes seg with c :: _ => c | [] => ""%pstring end.

 
Fixpoint hexokU (s : PrimString.string) (lo : N) (p : positive) : bool :=
  match p with
  | xH => match hex_byte_at s lo with Some _ => true | None => false end
  | xO q => andb (hexokU s lo q) (hexokU s (lo + N.pos q) q)
  | xI q => andb (andb (match hex_byte_at s lo with Some _ => true | None => false end) (hexokU s (N.succ lo) q))
                 (hexokU s (N.succ lo + N.pos q) q)
  end.

Lemma hexok_soundU : forall s p lo, hexokU s lo p = true ->
  forall i, (lo <= i)%N -> (i < lo + N.pos p)%N -> hex_byte_at s i <> None.
Proof.
  intros s p. induction p as [q IH | q IH |]; intros lo H i Hi1 Hi2; cbn [hexokU] in H.
  - apply andb_true_iff in H as (H & H3). apply andb_true_iff in H as (H1 & H2).
    replace (N.pos (xI q)) with (2 * N.pos q + 1)%N in Hi2 by reflexivity.
    destruct (N.eq_dec i lo) as [-> | NE].
    + destruct (hex_byte_at s lo) eqn:E; [discriminate | discriminate H1].
    + destruct (N.lt_ge_cases i (N.succ lo + N.pos q)) as [L | G].
      * apply (IH (N.succ lo) H2 i); lia.
      * apply (IH (N.succ lo + N.pos q)%N H3 i); lia.
  - apply andb_true_iff in H as (H1 & H2).
    replace (N.pos (xO q)) with (2 * N.pos q)%N in Hi2 by reflexivity.
    destruct (N.lt_ge_cases i (lo + N.pos q)) as [L | G].
    + apply (IH lo H1 i); lia.
    + apply (IH (lo + N.pos q)%N H2 i); lia.
  - assert (i = lo) by lia. subst i.
    destruct (hex_byte_at s lo) eqn:E; [discriminate | discriminate H].
Qed.

 
Definition chunk_okU (k : nat) : Prop :=
  hexokU (chunkU Ubsan_segment_003)
    (N.min (N.of_nat k * 65536) (Z.to_N (AddrUS.img_hi - AddrUS.seg3_lo) - 65536)) 65536 = true.

Lemma seg_hex_chunkU_00 : chunk_okU 0. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_01 : chunk_okU 1. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_02 : chunk_okU 2. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_03 : chunk_okU 3. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_04 : chunk_okU 4. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_05 : chunk_okU 5. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_06 : chunk_okU 6. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_07 : chunk_okU 7. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_08 : chunk_okU 8. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_09 : chunk_okU 9. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_10 : chunk_okU 10. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_11 : chunk_okU 11. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_12 : chunk_okU 12. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_13 : chunk_okU 13. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_14 : chunk_okU 14. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_15 : chunk_okU 15. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_16 : chunk_okU 16. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_17 : chunk_okU 17. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_18 : chunk_okU 18. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_19 : chunk_okU 19. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_20 : chunk_okU 20. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkU_21 : chunk_okU 21. Proof. vm_compute. reflexivity. Qed.

 
Lemma seg_hex_chunkU_s2 :
  hexokU (chunkU Ubsan_segment_002) 0 (Z.to_pos (AddrUS.seg3_lo - AddrUS.seg2_lo)) = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma seg_hex_rangeU : forall off, (off < Z.to_N (AddrUS.img_hi - AddrUS.seg3_lo))%N ->
  hex_byte_at (chunkU Ubsan_segment_003) off <> None.
Proof.
  intros off Ho.
  assert (S3 : (Z.to_N (AddrUS.img_hi - AddrUS.seg3_lo) <= 22 * 65536)%N) by (apply N.leb_le; vm_compute; reflexivity).
  pose proof (N.div_mod off 65536 ltac:(lia)) as DM. pose proof (N.mod_lt off 65536 ltac:(lia)) as ML.
  assert (QB : (off / 65536 < 22)%N) by lia.
  remember (N.to_nat (off / 65536)) as k eqn:Ek.
  assert (Hk : (k < 22)%nat) by lia.
  assert (CK : chunk_okU k).
  { clear - Hk.
    destruct k as [| k]; [exact seg_hex_chunkU_00 |].
    destruct k as [| k]; [exact seg_hex_chunkU_01 |].
    destruct k as [| k]; [exact seg_hex_chunkU_02 |].
    destruct k as [| k]; [exact seg_hex_chunkU_03 |].
    destruct k as [| k]; [exact seg_hex_chunkU_04 |].
    destruct k as [| k]; [exact seg_hex_chunkU_05 |].
    destruct k as [| k]; [exact seg_hex_chunkU_06 |].
    destruct k as [| k]; [exact seg_hex_chunkU_07 |].
    destruct k as [| k]; [exact seg_hex_chunkU_08 |].
    destruct k as [| k]; [exact seg_hex_chunkU_09 |].
    destruct k as [| k]; [exact seg_hex_chunkU_10 |].
    destruct k as [| k]; [exact seg_hex_chunkU_11 |].
    destruct k as [| k]; [exact seg_hex_chunkU_12 |].
    destruct k as [| k]; [exact seg_hex_chunkU_13 |].
    destruct k as [| k]; [exact seg_hex_chunkU_14 |].
    destruct k as [| k]; [exact seg_hex_chunkU_15 |].
    destruct k as [| k]; [exact seg_hex_chunkU_16 |].
    destruct k as [| k]; [exact seg_hex_chunkU_17 |].
    destruct k as [| k]; [exact seg_hex_chunkU_18 |].
    destruct k as [| k]; [exact seg_hex_chunkU_19 |].
    destruct k as [| k]; [exact seg_hex_chunkU_20 |].
    destruct k as [| k]; [exact seg_hex_chunkU_21 |].
    lia. }
  unfold chunk_okU in CK.
  apply (hexok_soundU _ _ _ CK off); rewrite Ek, N2Nat.id; lia.
Qed.

 
Local Ltac bvalU :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         end.

Lemma seg_read_hexU : forall (seg : Segment) (x : word),
  find_segment psegsUS (bv_unsigned x) 1 = Some seg -> seg_readable seg = true -> seg_bytes seg = [chunkU seg] ->
  (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)) < Z.to_N (Uint63.to_Z (PrimString.length (chunkU seg)) / 2))%N ->
  hex_byte_at (chunkU seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg))) <> None ->
  exists b, memory_read psegsUS x 1 = Some [b].
Proof.
  intros seg x FS RD SB LT HX. unfold memory_read. change (Z.of_N 1) with 1. rewrite FS, RD.
  cbv zeta. rewrite SB. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at]. cbv zeta.
  match goal with |- context [N.ltb ?a ?b] => rewrite (proj2 (N.ltb_lt a b) LT) end.
  destruct (hex_byte_at (chunkU seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)))) as [b |] eqn:E;
    [| exfalso; exact (HX eq_refl)].
  exists b. reflexivity.
Qed.

Lemma seg_rom_of_hexU : forall x : word, AddrUS.seg2_lo <= bv_unsigned x < AddrUS.img_hi -> seg_rom psegsUS x <> None.
Proof.
  intros x Hx.
  assert (MR : exists b, memory_read psegsUS x 1 = Some [b]).
  { pose proof (DUSImg.p_find_segment_1 (bv_unsigned x) ltac:(lia)) as FS.
    destruct (Z_lt_le_dec (bv_unsigned x) AddrUS.seg3_lo) as [L | G].
    -  
      assert (FS2 : find_segment psegsUS (bv_unsigned x) 1 = Some Ubsan_segment_002)
        by (rewrite FS; bvalU; reflexivity).
      assert (B2 : Z.of_N (seg_base Ubsan_segment_002) = AddrUS.seg2_lo) by (vm_compute; reflexivity).
      assert (C2 : Z.to_N (Uint63.to_Z (PrimString.length (chunkU Ubsan_segment_002)) / 2)
                   = Z.to_N (AddrUS.seg3_lo - AddrUS.seg2_lo)) by (vm_compute; reflexivity).
      apply (seg_read_hexU _ x FS2); [vm_compute; reflexivity | reflexivity | rewrite B2, C2; lia |].
      rewrite B2.
      assert (P2 : Z.pos (Z.to_pos (AddrUS.seg3_lo - AddrUS.seg2_lo)) = AddrUS.seg3_lo - AddrUS.seg2_lo)
        by (vm_compute; reflexivity).
      apply (hexok_soundU _ _ _ seg_hex_chunkU_s2); lia.
    -  
      assert (FS3 : find_segment psegsUS (bv_unsigned x) 1 = Some Ubsan_segment_003)
        by (rewrite FS; bvalU; reflexivity).
      assert (B3 : Z.of_N (seg_base Ubsan_segment_003) = AddrUS.seg3_lo) by (vm_compute; reflexivity).
      assert (C3 : Z.to_N (Uint63.to_Z (PrimString.length (chunkU Ubsan_segment_003)) / 2)
                   = Z.to_N (AddrUS.img_hi - AddrUS.seg3_lo)) by (vm_compute; reflexivity).
      apply (seg_read_hexU _ x FS3); [vm_compute; reflexivity | reflexivity | rewrite B3, C3; lia |].
      rewrite B3. apply seg_hex_rangeU. lia. }
  destruct MR as (b & MR).
  first [ unfold seg_rom; rewrite MR; discriminate | fail "seg_rom route" ].
Qed.

Section GzRheapWordU.
  Context {rc : runConstT}.

  Lemma gz_rheap_wordU : GzWordLawS.GZ_RHEAP_WORD DUSImg.psegsUS RMalloc_iface.RHEAP.
  Proof.
    intros st LB m k y x HR Hk Hy Hx.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LB m k HR Hk) as (A0 & A16 & N0 & AT & _).
     
    assert (Y0 : blk_addr k <= y - y mod 8 /\ 0 <= y mod 8 < 8) by (Z.div_mod_to_equations; lia).
    split.
    - destruct (GzRheapLawsU.rheap_tail_U st LB m k HR Hk) as (E & EE & E8 & _ & RD).
       
      assert (EW : y - y mod 8 + 8 <= E) by (Z.div_mod_to_equations; lia).
      apply RD. lia.
    - intros k' Hk' Hid Hin.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof st LB m k' HR Hk') as (B0 & B16 & M0 & BT & _).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st LB m k k' HR Hk Hk' (fun E => Hid (eq_sym E)))
        as [D | D].
      +  
        assert (W8 : y - y mod 8 + 8 <= blk_addr k') by (Z.div_mod_to_equations; lia).
        lia.
      +  
        lia.
  Qed.

   
  Lemma gz_static_wordU : GzWordLawS.GZ_STATIC_WORD DUSImg.psegsUS RMalloc_iface.RHEAP RMalloc_iface.rclient_addr.
  Proof.
    intros st LB LB0 m SP y x HR HSP HC HY NB WX.
    pose proof (@ATOP_lo rc) as HAL.
     
    assert (YI : AddrUS.seg2_lo <= y < AddrUS.img_hi).
    { destruct HC as [H | [(H & _) | H]]; [lia | exact H | exfalso; exact (NB H)]. }
     
    assert (XI : AddrUS.seg2_lo <= x < AddrUS.img_hi) by (Z.div_mod_to_equations; lia).
    split.
    - assert (UX : bv_unsigned (Mem.wa x) = x) by (unfold Mem.wa; apply unsigned_lit; lia).
      unfold mrd. destruct (m (Mem.wa x)) as [b |]; [exists b; reflexivity |].
      destruct (seg_rom psegsUS (Mem.wa x)) as [b |] eqn:E; [exists b; reflexivity |].
      exfalso. apply (seg_rom_of_hexU (Mem.wa x)); [rewrite UX; exact XI | exact E].
    - intros (k & Hk & Hxk).
      destruct (RMalloc_ifaceP.RHEAP_block_range_proof st LB m k HR Hk) as (_ & _ & _ & _ & OUT).
      destruct OUT as [O1 | O2]; lia.
  Qed.
End GzRheapWordU.
