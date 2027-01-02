(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import PrimString PrimInt63.
From Stdlib Require Uint63.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMallocRep RMalloc_iface RMalloc_ifaceP SchedRepS GzCallConcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
Import ListNotations.
Open Scope Z_scope.

 
Definition astr_nul_wP : Z := AddrPS.d_sc_astr + 40000 - (AddrPS.d_sc_astr + 40000) mod 8.

 
Definition seg_holds_wP (sg : Segment) : bool :=
  match seg_kind sg with SegLoader => true | _ => false end
  && (Z.of_N (seg_base sg) <=? astr_nul_wP) && (astr_nul_wP + 8 <=? Z.of_N (seg_base sg) + Z.of_N (seg_size sg)).

 
Lemma astr_nul_w_segP :
  Exists (fun sg => seg_kind sg = SegLoader /\ Z.of_N (seg_base sg) <= astr_nul_wP
                    /\ astr_nul_wP + 8 <= Z.of_N (seg_base sg) + Z.of_N (seg_size sg)) DPSImg.psegsS
  /\ (forall a, astr_nul_wP <= a < astr_nul_wP + 8 -> seg_rom DPSImg.psegsS (Mem.wa a) <> None).
Proof.
  split.
  - assert (E : existsb seg_holds_wP DPSImg.psegsS = true) by (vm_compute; reflexivity).
    apply existsb_exists in E. destruct E as (sg & Hin & Hs).
    apply Exists_exists. exists sg. split; [exact Hin|].
    unfold seg_holds_wP in Hs. apply andb_prop in Hs as [Hs H2]. apply andb_prop in Hs as [Hk H1].
    apply Z.leb_le in H1. apply Z.leb_le in H2.
    split; [destruct (seg_kind sg); first [reflexivity | discriminate Hk]|]. split; assumption.
  - intros a Ha.
    assert (H : forallb (fun i => match seg_rom DPSImg.psegsS (Mem.wa (astr_nul_wP + Z.of_nat i)) with
                                  | Some _ => true | None => false end) (seq 0 8) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in H. specialize (H (Z.to_nat (a - astr_nul_wP)) ltac:(apply in_seq; lia)).
    rewrite Z2Nat.id in H by lia.
    replace (astr_nul_wP + (a - astr_nul_wP)) with a in H by lia.
    destruct (seg_rom DPSImg.psegsS (Mem.wa a)); [discriminate | discriminate H].
Qed.

 
Lemma astr_nul_w_atopP {rc : runConstT} : astr_nul_wP + 8 <= ATOP.
Proof.
  pose proof (@ATOP_range rc) as AR.
  assert (B : astr_nul_wP + 8 <= ATOP_MIN) by (apply Z.leb_le; vm_compute; reflexivity).
  lia.
Qed.

 
Lemma astr_nul_w_not_heapP {rc : runConstT} : forall s LB m b a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP s LB m -> In b LB ->
  astr_nul_wP <= a < astr_nul_wP + 8 -> ~ (blk_addr b <= a < blk_addr b + blk_size b).
Proof.
  intros s LB m b a HP Hb Ha Hr.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb)
    as (_ & _ & _ & _ & IMG).
  assert (L : AddrPS.img_lo <= astr_nul_wP) by (apply Z.leb_le; vm_compute; reflexivity).
  assert (H : astr_nul_wP + 8 <= AddrPS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
  destruct IMG as [I|I]; clear - I L H Ha Hr; lia.
Qed.

 
Lemma astr_nul_w_not_gzfpP {rc : runConstT} : forall s LB m (L : N -> option block) p g a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP s LB m ->
  (forall x, GzStateP.gzfp L p g x -> in_block LB x) ->
  astr_nul_wP <= a < astr_nul_wP + 8 -> ~ GzStateP.gzfp L p g a.
Proof.
  intros s LB m L p g a HP FP Ha G. destruct (FP a G) as (b & Hb & Hr).
  exact (astr_nul_w_not_heapP s LB m b a HP Hb Ha Hr).
Qed.

 
Ltac apart_wP Ha R :=
  lazymatch type of R with
  | ?L <= _ < ?H =>
      let LB := fresh "LBw" in
      first [ (assert (LB : astr_nul_wP + 8 <= L) by (apply Z.leb_le; vm_compute; reflexivity))
            | (assert (LB : H <= astr_nul_wP) by (apply Z.leb_le; vm_compute; reflexivity)) ];
      clear - Ha R LB; lia
  end.

 
Lemma astr_nul_w_not_xsysP : forall a, astr_nul_wP <= a < astr_nul_wP + 8 ->
  ~ GzCallP.gz_xsys AddrPS.d_fabsent GzCallConcP.gzc_sched_fp
      (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP) a.
Proof.
  intros a Ha XS. destruct XS as [R|[R|R]]; [apart_wP Ha R| apart_wP Ha R|].
  destruct R as [R|R]; apart_wP Ha R.
Qed.

 

 
Definition chunkP (seg : Segment) : PrimString.string :=
  match seg_bytes seg with c :: _ => c | [] => ""%pstring end.

 
Fixpoint hexokP (s : PrimString.string) (lo : N) (p : positive) : bool :=
  match p with
  | xH => match hex_byte_at s lo with Some _ => true | None => false end
  | xO q => andb (hexokP s lo q) (hexokP s (lo + N.pos q) q)
  | xI q => andb (andb (match hex_byte_at s lo with Some _ => true | None => false end) (hexokP s (N.succ lo) q))
                 (hexokP s (N.succ lo + N.pos q) q)
  end.

Lemma hexok_soundP : forall s p lo, hexokP s lo p = true ->
  forall i, (lo <= i)%N -> (i < lo + N.pos p)%N -> hex_byte_at s i <> None.
Proof.
  intros s p. induction p as [q IH | q IH |]; intros lo H i Hi1 Hi2; cbn [hexokP] in H.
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

 
Definition chunk_okP (k : nat) : Prop :=
  hexokP (chunkP Plain_segment_003)
    (N.min (N.of_nat k * 65536) (Z.to_N (AddrPS.img_hi - AddrPS.seg3_lo) - 65536)) 65536 = true.

Lemma seg_hex_chunkP_00 : chunk_okP 0. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_01 : chunk_okP 1. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_02 : chunk_okP 2. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_03 : chunk_okP 3. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_04 : chunk_okP 4. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_05 : chunk_okP 5. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_06 : chunk_okP 6. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_07 : chunk_okP 7. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_08 : chunk_okP 8. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_09 : chunk_okP 9. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_10 : chunk_okP 10. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_11 : chunk_okP 11. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_12 : chunk_okP 12. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_13 : chunk_okP 13. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_14 : chunk_okP 14. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_15 : chunk_okP 15. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_16 : chunk_okP 16. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_17 : chunk_okP 17. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_18 : chunk_okP 18. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_19 : chunk_okP 19. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_20 : chunk_okP 20. Proof. vm_compute. reflexivity. Qed.
Lemma seg_hex_chunkP_21 : chunk_okP 21. Proof. vm_compute. reflexivity. Qed.

 
Lemma seg_hex_chunkP_s2 :
  hexokP (chunkP Plain_segment_002) 0 (Z.to_pos (AddrPS.seg3_lo - AddrPS.seg2_lo)) = true.
Proof. vm_compute. reflexivity. Qed.

 
Lemma seg_hex_rangeP : forall off, (off < Z.to_N (AddrPS.img_hi - AddrPS.seg3_lo))%N ->
  hex_byte_at (chunkP Plain_segment_003) off <> None.
Proof.
  intros off Ho.
  assert (S3 : (Z.to_N (AddrPS.img_hi - AddrPS.seg3_lo) <= 22 * 65536)%N) by (apply N.leb_le; vm_compute; reflexivity).
  pose proof (N.div_mod off 65536 ltac:(lia)) as DM. pose proof (N.mod_lt off 65536 ltac:(lia)) as ML.
  assert (QB : (off / 65536 < 22)%N) by lia.
  remember (N.to_nat (off / 65536)) as k eqn:Ek.
  assert (Hk : (k < 22)%nat) by lia.
  assert (CK : chunk_okP k).
  { clear - Hk.
    destruct k as [| k]; [exact seg_hex_chunkP_00 |].
    destruct k as [| k]; [exact seg_hex_chunkP_01 |].
    destruct k as [| k]; [exact seg_hex_chunkP_02 |].
    destruct k as [| k]; [exact seg_hex_chunkP_03 |].
    destruct k as [| k]; [exact seg_hex_chunkP_04 |].
    destruct k as [| k]; [exact seg_hex_chunkP_05 |].
    destruct k as [| k]; [exact seg_hex_chunkP_06 |].
    destruct k as [| k]; [exact seg_hex_chunkP_07 |].
    destruct k as [| k]; [exact seg_hex_chunkP_08 |].
    destruct k as [| k]; [exact seg_hex_chunkP_09 |].
    destruct k as [| k]; [exact seg_hex_chunkP_10 |].
    destruct k as [| k]; [exact seg_hex_chunkP_11 |].
    destruct k as [| k]; [exact seg_hex_chunkP_12 |].
    destruct k as [| k]; [exact seg_hex_chunkP_13 |].
    destruct k as [| k]; [exact seg_hex_chunkP_14 |].
    destruct k as [| k]; [exact seg_hex_chunkP_15 |].
    destruct k as [| k]; [exact seg_hex_chunkP_16 |].
    destruct k as [| k]; [exact seg_hex_chunkP_17 |].
    destruct k as [| k]; [exact seg_hex_chunkP_18 |].
    destruct k as [| k]; [exact seg_hex_chunkP_19 |].
    destruct k as [| k]; [exact seg_hex_chunkP_20 |].
    destruct k as [| k]; [exact seg_hex_chunkP_21 |].
    lia. }
  unfold chunk_okP in CK.
  apply (hexok_soundP _ _ _ CK off); rewrite Ek, N2Nat.id; lia.
Qed.

 
Local Ltac bvalP :=
  repeat match goal with
         | |- context [?x <=? ?y] => first [ rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia ]
         end.

Lemma seg_read_hexP : forall (seg : Segment) (x : word),
  find_segment psegsS (bv_unsigned x) 1 = Some seg -> seg_readable seg = true -> seg_bytes seg = [chunkP seg] ->
  (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)) < Z.to_N (Uint63.to_Z (PrimString.length (chunkP seg)) / 2))%N ->
  hex_byte_at (chunkP seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg))) <> None ->
  exists b, memory_read psegsS x 1 = Some [b].
Proof.
  intros seg x FS RD SB LT HX. unfold memory_read. change (Z.of_N 1) with 1. rewrite FS, RD.
  cbv zeta. rewrite SB. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at]. cbv zeta.
  match goal with |- context [N.ltb ?a ?b] => rewrite (proj2 (N.ltb_lt a b) LT) end.
  destruct (hex_byte_at (chunkP seg) (Z.to_N (bv_unsigned x - Z.of_N (seg_base seg)))) as [b |] eqn:E;
    [| exfalso; exact (HX eq_refl)].
  exists b. reflexivity.
Qed.

Lemma seg_rom_of_hexP : forall x : word, AddrPS.seg2_lo <= bv_unsigned x < AddrPS.img_hi -> seg_rom psegsS x <> None.
Proof.
  intros x Hx.
  assert (MR : exists b, memory_read psegsS x 1 = Some [b]).
  { pose proof (DPSImg.p_find_segment_1 (bv_unsigned x) ltac:(lia)) as FS.
    destruct (Z_lt_le_dec (bv_unsigned x) AddrPS.seg3_lo) as [L | G].
    -  
      assert (FS2 : find_segment psegsS (bv_unsigned x) 1 = Some Plain_segment_002)
        by (rewrite FS; bvalP; reflexivity).
      assert (B2 : Z.of_N (seg_base Plain_segment_002) = AddrPS.seg2_lo) by (vm_compute; reflexivity).
      assert (C2 : Z.to_N (Uint63.to_Z (PrimString.length (chunkP Plain_segment_002)) / 2)
                   = Z.to_N (AddrPS.seg3_lo - AddrPS.seg2_lo)) by (vm_compute; reflexivity).
      apply (seg_read_hexP _ x FS2); [vm_compute; reflexivity | reflexivity | rewrite B2, C2; lia |].
      rewrite B2.
      assert (P2 : Z.pos (Z.to_pos (AddrPS.seg3_lo - AddrPS.seg2_lo)) = AddrPS.seg3_lo - AddrPS.seg2_lo)
        by (vm_compute; reflexivity).
      apply (hexok_soundP _ _ _ seg_hex_chunkP_s2); lia.
    -  
      assert (FS3 : find_segment psegsS (bv_unsigned x) 1 = Some Plain_segment_003)
        by (rewrite FS; bvalP; reflexivity).
      assert (B3 : Z.of_N (seg_base Plain_segment_003) = AddrPS.seg3_lo) by (vm_compute; reflexivity).
      assert (C3 : Z.to_N (Uint63.to_Z (PrimString.length (chunkP Plain_segment_003)) / 2)
                   = Z.to_N (AddrPS.img_hi - AddrPS.seg3_lo)) by (vm_compute; reflexivity).
      apply (seg_read_hexP _ x FS3); [vm_compute; reflexivity | reflexivity | rewrite B3, C3; lia |].
      rewrite B3. apply seg_hex_rangeP. lia. }
  destruct MR as (b & MR).
  first [ unfold seg_rom; rewrite MR; discriminate | fail "seg_rom route" ].
Qed.

Section GzStaticWordP.
  Context {rc : runConstT}.

   
  Lemma gz_static_wordP : GzWordLawS.GZ_STATIC_WORD DPSImg.psegsS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.rclient_addr.
  Proof.
    intros st LB LB0 m SP y x HR HSP HC HY NB WX.
    pose proof (@ATOP_lo rc) as HAL.
     
    assert (YI : AddrPS.seg2_lo <= y < AddrPS.img_hi).
    { destruct HC as [H | [(H & _) | H]]; [lia | exact H | exfalso; exact (NB H)]. }
     
    assert (XI : AddrPS.seg2_lo <= x < AddrPS.img_hi) by (Z.div_mod_to_equations; lia).
    split.
    - assert (UX : bv_unsigned (Mem.wa x) = x) by (unfold Mem.wa; apply unsigned_lit; lia).
      unfold mrd. destruct (m (Mem.wa x)) as [b |]; [exists b; reflexivity |].
      destruct (seg_rom psegsS (Mem.wa x)) as [b |] eqn:E; [exists b; reflexivity |].
      exfalso. apply (seg_rom_of_hexP (Mem.wa x)); [rewrite UX; exact XI | exact E].
    - intros (k & Hk & Hxk).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof st LB m k HR Hk)
        as (_ & _ & _ & _ & OUT).
      destruct OUT as [O1 | O2]; lia.
  Qed.
End GzStaticWordP.
