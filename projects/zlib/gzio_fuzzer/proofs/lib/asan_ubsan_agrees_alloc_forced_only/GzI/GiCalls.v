(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 400 of its 449 lines of code are new or changed and 426 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzI/GiCalls.v of this fuzz target, with its module paths changed. *)
                                                  
(** * GzI.GiCalls — inflateInit2(strm, 31) and inflateEnd as calls on gzio_fuzzer's image, over the moved
(* reloc_lits: moved to the unpatched link (inv3) *)
    allocator kit

    The callee contracts gz_look and gzclose_r need (step c4), in the shape of the source's
    [P.Zlib_iface.inflateInit_stmt] / [P.Zc_iface.inflateEnd_stmtX], with the world reduced to what the
    allocator kit's [MallocP.RMalloc_iface.rmalloc_stmt] / [rfree_stmt] read ([gi_world]) and the stream in
    a heap block (the gz_state's) instead of on the stack:
    - [gi_init2_ok]: inflateInit2_(strm, 31, "1.4", 112) refines [raw_malloc 7176] (zlib 1.4); on success the
      stream holds the light inflate state [GzI.GiEnd.gi_rep] in the new block and returns Z_OK, else
      Z_MEM_ERROR with the stream's public part kept;
    - [gi_end_ok]: inflateEnd on such a stream refines [raw_free p] and returns Z_OK.
    The machine segments are [GzI.GiInit2] / [GzI.GiEnd]; [gi_recast] cuts a fresh 7160-byte block the
    way the inflate state's fields lie. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem Cells Tac Image ZBridge SysStep ITree Nodes Arr Frame Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prog Monad MI_Kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import GiKit GiReset2 GiInit2 GiEnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ------------------------------------------------------------------------- *)
(* Cutting a fresh block into the inflate state's fields                     *)
(* ------------------------------------------------------------------------- *)

Fixpoint cfirstn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => [] | S n', c :: l' => c :: cfirstn n' l' | S _, [] => [] end.
Fixpoint cskipn (n : nat) (l : list cell) : list cell :=
  match n, l with O, _ => l | S n', _ :: l' => cskipn n' l' | S _, [] => [] end.
Lemma cfirstn_cskipn : forall n l, cfirstn n l ++ cskipn n l = l.
Proof. induction n as [|n IH]; intros [|c l]; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

(** [P.Printf_lib]'s two byte-list lemmas (that file also defines a [zs] of its own). *)
Lemma gi_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma gi_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (gi_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma gi_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (gi_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8)) with (2^64) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply gi_Z_to_le_bytes_to_Z.
Qed.
Lemma gi_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (gi_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply gi_Z_to_le_bytes_to_Z.
Qed.

Lemma gi_cb8 : forall m A pre post bs, rw_cells psegs m A (pre ++ CB 8 bs :: post) ->
  rw_cells psegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gi_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma gi_cb4 : forall m A pre post bs, rw_cells psegs m A (pre ++ CB 4 bs :: post) ->
  rw_cells psegs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gi_le4_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** Turn the cell at index [k] (a CB 8 or CB 4) into a C8 / C4. *)
Ltac cb_conv H k :=
  lazymatch type of H with rw_cells _ ?m ?A ?cs =>
    let pre := eval cbv [cfirstn] in (cfirstn k cs) in
    let rest := eval cbv [cskipn] in (cskipn k cs) in
    lazymatch rest with
    | CB 8 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 8 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (gi_cb8 m A pre post b) in H; cbn [app] in H
    | CB 4 ?b :: ?post =>
        let E := fresh in
        assert (E : cs = pre ++ CB 4 b :: post) by reflexivity; rewrite E in H; clear E;
        apply (gi_cb4 m A pre post b) in H; cbn [app] in H
    end
  end.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma gi_recast : forall m A (junk : list byte),
  rw_cells psegs m A [CB (Z.to_nat 7160) junk] ->
  exists v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144
         vT vwas padT,
    rw_cells psegs m A (gi_rawA v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144)
    /\ rw_cells psegs m (A + 7144) [C8 vT; C4 vwas; CB 4 padT].
Proof.
  (* 1.3.1's 7160-byte cut, as at 1.3.1 (the relocation pass had moved two of its constants only); unused at 1.4,
     where [GiInit2.gi2_block] takes the 7176-byte block whole *)
  intros m A junk H.
  apply (rw_cells_split_CB psegs m A [] (Z.to_nat 7160) junk []
           [8;4;4;4;4;8;8;8;8;4;4;8;8;8;4;4;4;4;8;8;4;4;4;4;4;4;8;6992;8;4;4]%nat) in H; [|reflexivity].
  cbn [app mk_CB_cells] in H.
  cb_conv H 0%nat. cb_conv H 1%nat. cb_conv H 2%nat. cb_conv H 3%nat. cb_conv H 4%nat. cb_conv H 5%nat. cb_conv H 6%nat.
  cb_conv H 7%nat. cb_conv H 8%nat. cb_conv H 9%nat. cb_conv H 10%nat. cb_conv H 11%nat. cb_conv H 12%nat. cb_conv H 13%nat.
  cb_conv H 14%nat. cb_conv H 15%nat. cb_conv H 16%nat. cb_conv H 17%nat. cb_conv H 18%nat. cb_conv H 19%nat. cb_conv H 20%nat.
  cb_conv H 21%nat. cb_conv H 22%nat. cb_conv H 23%nat. cb_conv H 24%nat. cb_conv H 25%nat. cb_conv H 26%nat.
  cb_conv H 28%nat. cb_conv H 29%nat.
  rewrite <- (cfirstn_cskipn 27) in H. apply rw_cells_app in H. destruct H as [H1 H2]. cbv [cfirstn cskipn] in H1, H2.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H2.
  rewrite <- (cfirstn_cskipn 1) in H2. apply rw_cells_app in H2. destruct H2 as [_ H3]. cbv [cfirstn cskipn] in H3.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H3.
  replace (A + 152 + 6992) with (A + 7144) in H3 by lia.
  do 30 eexists. split; [unfold gi_rawA; exact H1| exact H3].
Qed.

(* ------------------------------------------------------------------------- *)
(* The world the calls need                                                  *)
(* ------------------------------------------------------------------------- *)

(** What the allocator kit's contracts read: the heap with its live blocks [LB], the auxiliary vector,
    the stack from [lo] to [sp], errno, the thread pointer, the memory invariant. *)
Definition gi_world (m : mem) (s : PState) (LB : list block) (sp tp : word) (B lo : Z) (errv : word) : Prop :=
  RHEAP s LB m /\ rauxv_ok m B /\ bv_unsigned sp <= B /\ B < 2^63 /\ stk psegs m lo (bv_unsigned sp)
  /\ alloc_ceiling <= lo /\ rw_cells psegs m (errno_addr tp) [C4 errv] /\ tp = wz RATP /\ mem_inv psegs m.

(** The instance facts about the heap representation the source proves (P.Drv_kit). *)
Definition gi_RHEAP_frame_stmt : Prop := forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono psegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Definition gi_RHEAP_blocks_nodup_stmt : Prop := forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Definition gi_RHEAP_blocks_disjoint_stmt : Prop := forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.

(** The client's memory outside [X] is unchanged (the source's [lx_pres]). *)
Definition gi_pres (LB : list block) (SP : Z) (X : list (Z * Z)) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> outside X a ->
    m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Definition GI_INIT2_STACK : Z := 128 + RMALLOC_STACK.
Definition GI_END_STACK : Z := 64 + RFREE_STACK.

(** The stream [S] lies in one of the client's blocks. *)
Definition strm_in_blk (LB : list block) (S : Z) : Prop :=
  0x60000 <= S /\ exists b, In b LB /\ blk_addr b <= S /\ S + 112 <= blk_addr b + blk_size b.

Definition gi_init2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' errv',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ gi_pres LB (bv_unsigned sp) [(S, S + 112)] m m'
    /\ match r with
       | Some p => exists A,
           a0 = wz 0 /\ gi_world m' s' ((p, A, 7176) :: LB) sp tp B lo errv'
           /\ rblock_range A 7176 /\ (raddr_exposed s 7176 -> A = ptr_addr s' p)
           /\ rw_cells psegs m' S (gi_pub ni ai 0 no ao 0 p1 p2) /\ gi_rep m' S A
       | None =>
           a0 = wz (-4) /\ gi_world m' s' LB sp tp B lo errv'
           /\ rw_cells psegs m' S (gi_pub ni ai ti no ao to p1 p2) /\ exists j, rw_cells psegs m' (S + 48) [CB 64 j]
       end.

(** inflateInit2_(strm, 31, "1.4", 112) with zalloc / zfree / opaque NULL (as gz_look sets them).  At 1.4 the
    default zalloc / zfree are computed pc-relative (no GOT read) and the state is 7176 bytes. *)
Definition gi_init2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv : word),
  gi_world m s LB sp tp B lo errv ->
  rw_cells psegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_blk LB S -> S + 112 <= lo ->
  lo <= bv_unsigned sp - GI_INIT2_STACK ->
  a0 = wz S -> a1 = wz 31 -> a2 = wz A_ZVERSION_GZ -> a3 = wz GI_ZS_SIZE ->
  implM psegs (raw_malloc 7176) s
        (gi_init2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB S ni ai ti no ao to p1 p2 lo B m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GI_INFLATEINIT2_) fc None m (seg_rom psegs)).

Definition gi_RHEAP_block_range_stmt : Prop := forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).

(** [P.F_fwrite.implM_post_evt''] (that file is compress_fuzzer's). *)
Lemma gi_impl_post_evt : forall {R} (t : itree node R) (Q Q' : R -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) t Q ms -> (forall r ms', Q r ms' -> evt psegs (Q' r) ms') ->
  impl psegs (at_node psegs) t Q' ms.
Proof.
  (* with or without gzio's Pick constructor (patches/100-Lib-ITree.patch): one alternative per case *)
  induction t; intros Q Q' ms Ht HQ; cbn in *.
  all: first
    [ eapply evt_cut; [exact Ht|]; intros ms' H'; apply HQ; exact H'
    | eapply evt_mono; [exact Ht|]; intros ms1 [Hat Hk]; split; [exact Hat|]; intros rsp; eauto
    | destruct Ht as [bs Ht']; exists bs; eauto ].
Qed.
Lemma implM_post_evt'' : forall {St A} (c : M St A) s Q Q' ms,
  implM psegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt psegs (Q' a s') ms') ->
  implM psegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *. eapply gi_impl_post_evt; [exact H|].
  intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

Ltac disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.
Ltac fw_tac := repeat (apply Forall_cons; [cbn [fst snd]; split; lia|]); apply Forall_nil.

Section INIT.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : gi_RHEAP_frame_stmt.
  Hypothesis HBR : gi_RHEAP_block_range_stmt.
  Hypothesis HND : gi_RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : gi_RHEAP_blocks_disjoint_stmt.

  Theorem gi_init2_ok : gi_init2_stmt.
  Proof.
    unfold gi_init2_stmt. intros until errv. intros ENV ZS SIB SLO LOSP -> -> -> ->.
    destruct ENV as (HP & AUX & SPB & B63 & STK & CEIL & ERR & TP & MI).
    pose proof alloc_ceiling_range as CR.
    pose proof SIB as (S3f & bS & HbS & HbS1 & HbS2).
    pose proof (HBR _ _ _ bS HP HbS) as (RS1 & RS2 & RS3 & RS4 & RS5).
    unfold GI_INIT2_STACK, RMALLOC_STACK in LOSP.
    eapply implM_evt; [exact (gi2_to_malloc S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 (wz 31)
                                a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                                STK ltac:(lia) ltac:(lia) ZS ltac:(lia) (or_intror S3f) SLO ltac:(lia) MI)|].
    intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (WOK1 : Forall (rclient_write_ok LB) [(lo, bv_unsigned sp); (S, S + 112)]).
    { constructor; [left; cbn; lia|]. constructor; [|constructor]. right; right. exists bS. cbn [fst snd]. split; [exact HbS| lia]. }
    pose proof (HFRAME s LB m m1 _ HP MU1 WM1 WOK1) as HP1.
    assert (AUX1 : rauxv_ok m1 B).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL.
      constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
    assert (ERR1 : rw_cells psegs m1 (errno_addr tp) [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1|]. rewrite TP, unsigned_lit by (unfold RATP; lia).
      unfold RATP. disj. }
    eapply implM_post_evt''.
    { eapply (MALLOC (wz PC_GI2_RET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' s0 (wz S) (wz 7176) a1' a2' a3' a4' a5' a6' a7'
                     (wz 31) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s LB 7176 lo B errv);
        [exact HP1| exact AUX1| rewrite E32; lia| rewrite E32; exact STK1| exact CEIL| rewrite E32; unfold RMALLOC_STACK; lia
        | exact ERR1| exact MI1| exact TP| reflexivity| lia]. }
    intros r st' ms2 PO.
    destruct PO as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & errv2
                    & -> & MI2 & STK2 & ERR2 & AUX2 & HPR & EFA & ESO & HR).
    rewrite E32 in STK2, HPR.
    replace (ret_pc (wz PC_GI2_RET)) with (wz PC_GI2_RET) by (symmetry; apply ret_pc_even; [unfold PC_GI2_RET; lia| reflexivity]).
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rheap_pres_rw_cells LB (bv_unsigned sp + -32) m1 m2 _ _ HPR FR). left. lia. }
    assert (ZS2 : rw_cells psegs m2 S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])).
    { apply (rheap_pres_rw_cells LB (bv_unsigned sp + -32) m1 m2 _ _ HPR ZS1). right; right. exists bS. split; [exact HbS|].
      unfold gi_pub. cbn [app cells_size csize Nat.add]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    (* the client's memory outside the stream, from m to m2 *)
    assert (PRES2 : gi_pres LB (bv_unsigned sp) [(S, S + 112)] m m2).
    { intros a Ha Hc Hx. assert (HoW : outside [(lo, bv_unsigned sp); (S, S + 112)] a).
      { cbn [outside] in Hx |- *. destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [repeat split; lia| repeat split; lia|].
        pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). repeat split; lia. }
      assert (E1 : m1 (wa a) = m (wa a)) by (apply MU1; rewrite wa_unsigned by lia; exact HoW).
      assert (Hc' : rclient_addr LB (bv_unsigned sp + -32) a).
      { destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc]. }
      destruct (HPR a Ha Hc') as [E2 W2].
      split; [congruence|]. intros Hw. apply W2. apply WM1. exact Hw. }
    destruct r as [p|].
    - destruct HR as (A & junk & EA & RBR & HP2 & WJ & HEXP). subst a0''.
      pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
      assert (SEP : forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + 7176 <= blk_addr b).
      { intros b Hb. pose proof (HND _ _ _ HP2) as ND. cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
        change (blk_id (p, A, 7176)) with p in NI.
        assert (Hid : blk_id b <> p) by (intros E; apply NI; rewrite <- E; apply in_map; exact Hb).
        destruct (HBD _ _ _ (p, A, 7176) b HP2 (or_introl eq_refl) (or_intror Hb) (fun E => Hid (eq_sym E))) as [D|D];
          cbn [blk_addr blk_size fst snd] in D; lia. }
      assert (SA : S + 112 <= A \/ A + 7176 <= S) by (destruct (SEP bS HbS); lia).
      eapply evt_mono; [exact (gi2_block S A lo ni ai ti no ao to p1 p2 jstate jrest junk
                                 ra sp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3'' t4'' t5'' t6'' s0 s1 s0 F fc m2
                                 FR2 STK2 ltac:(lia) ltac:(lia) ZS2 WJ ltac:(lia) SLO ltac:(lia) RB1 ltac:(lia) SA MI2)|].
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA'
                  & GM' & GT').
      unfold gi_init2_post. exists u0, u1, u2, (wz 0), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', errv2.
      split; [reflexivity|]. split; [exact EFA|]. split; [exact ESO|].
      split.
      { intros a Ha Hc Hx. destruct (PRES2 a Ha Hc Hx) as [E2 W2].
        assert (HoW : outside [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] a).
        { cbn [outside] in Hx |- *. destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [repeat split; lia| repeat split; lia|].
          pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). pose proof (SEP b Hb). repeat split; lia. }
        assert (E3 : m' (wa a) = m2 (wa a)) by (apply MU'; rewrite wa_unsigned by lia; exact HoW).
        split; [congruence|]. intros Hw. apply WM'. apply W2. exact Hw. }
      exists A. split; [reflexivity|].
      split.
      { unfold gi_world. split.
        { eapply HFRAME; [exact HP2| exact MU'| exact WM'|].
          constructor; [left; cbn; lia|]. constructor.
          { right; right. exists bS. split; [right; exact HbS|]. cbn [fst snd]. lia. }
          constructor; [right; right; exists (p, A, 7176); split; [left; reflexivity|]; cbn [blk_addr blk_size fst snd]; lia|].
          constructor. }
        split. { eapply rauxv_ok_frame; [exact AUX2| exact MU'| exact WM'|]. unfold RAUXV_CELL.
                 fw_tac. }
        split; [exact SPB|]. split; [exact B63|]. split; [exact STK'|]. split; [exact CEIL|].
        split. { eapply rw_cells_transport; [exact ERR2| exact MU'| exact WM'|]. rewrite TP, unsigned_lit by (unfold RATP; lia).
                 unfold RATP. disj. }
        split; [exact TP| exact MI']. }
      split; [exact RBR|]. split; [exact HEXP|].
      apply rw_cells_app in ZS'. destruct ZS' as [ZP ZQ].
      replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) in ZQ
        by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
      split; [exact ZP|]. split.
      + exists (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (wz 0), (gi_zeros 4).
        split; [exact GA'| exact GT'].
      + exists (gi_dt14 (firstn 8 jrest)), (firstn 8 (skipn 8 (skipn 8 jrest))). unfold gi_priv. exact ZQ.
    - destruct HR as (EA & HP2). subst a0''.
      eapply evt_mono; [exact (gi2_null lo ra sp gp tp t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3'' t4'' t5'' t6'' s0 s1 s0 (wz S) (wz 31) F fc m2 FR2 STK2 ltac:(lia) ltac:(lia) ltac:(lia) MI2)|].
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK').
      unfold gi_init2_post. exists u0, u1, u2, (wz (-4)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', errv2.
      split; [reflexivity|]. split; [exact EFA|]. split; [exact ESO|].
      split.
      { intros a Ha Hc Hx. destruct (PRES2 a Ha Hc Hx) as [E2 W2].
        assert (HoW : outside [(lo, bv_unsigned sp)] a).
        { cbn [outside] in Hx |- *. destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [repeat split; lia| repeat split; lia|].
          pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). repeat split; lia. }
        assert (E3 : m' (wa a) = m2 (wa a)) by (apply MU'; rewrite wa_unsigned by lia; exact HoW).
        split; [congruence|]. intros Hw. apply WM'. apply W2. exact Hw. }
      split; [reflexivity|].
      split.
      { unfold gi_world. split.
        { eapply HFRAME; [exact HP2| exact MU'| exact WM'|]. constructor; [left; cbn; lia| constructor]. }
        split. { eapply rauxv_ok_frame; [exact AUX2| exact MU'| exact WM'|]. unfold RAUXV_CELL. fw_tac. }
        split; [exact SPB|]. split; [exact B63|]. split; [exact STK'|]. split; [exact CEIL|].
        split. { eapply rw_cells_transport; [exact ERR2| exact MU'| exact WM'|]. rewrite TP, unsigned_lit by (unfold RATP; lia).
                 unfold RATP. disj. }
        split; [exact TP| exact MI']. }
      apply (rw_cells_transport psegs [(lo, bv_unsigned sp)] m2 m') in ZS2; [| exact MU'| exact WM'|
        unfold gi_pub; cbn [app cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ disjoint_from]; split; [lia| exact I]].
      apply rw_cells_app in ZS2. destruct ZS2 as [ZP ZQ].
      replace (S + Z.of_nat (cells_size (gi_pub ni ai ti no ao to p1 p2))) with (S + 48) in ZQ
        by (unfold gi_pub; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia).
      split; [exact ZP|]. destruct (rw_cells_forget psegs m' _ _ ZQ) as (j & Hj). exists j. exact Hj.
  Qed.
End INIT.

(* ------------------------------------------------------------------------- *)
(* inflateEnd                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma gi_bptr_eqb_refl : forall p : bptr, bptr_eqb p p = true.
Proof. intros [a z]. unfold bptr_eqb. cbn [fst snd]. rewrite (proj2 (aptr_eqb_eq a a) eq_refl), Z.eqb_refl. reflexivity. Qed.
Lemma gi_bptr_eqb_eq : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [a z] [b w] E. unfold bptr_eqb in E. cbn [fst snd] in E. apply andb_true_iff in E. destruct E as [E1 E2].
  apply aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.

(** [P.Drv_kit.lb_remove_head]. *)
Lemma gi_lb_remove_head : forall pb D n LB, List.NoDup (map blk_id ((pb, D, n) :: LB)) -> lb_remove pb ((pb, D, n) :: LB) = LB.
Proof.
  intros pb D n LB ND. cbn [map] in ND. inversion ND as [|x l NI ND']; subst. clear ND.
  unfold lb_remove. cbn. rewrite gi_bptr_eqb_refl. cbn.
  induction LB as [|b LB IH]; [reflexivity|]. cbn.
  destruct (bptr_eqb (blk_id b) pb) eqn:E.
  - exfalso. apply NI. left. apply gi_bptr_eqb_eq in E. exact E.
  - cbn. f_equal. apply IH; [intros Hin; apply NI; right; exact Hin| inversion ND'; assumption].
Qed.

(** zcfree(opaque, ptr): [mv a0, a1; j free]. *)
Lemma gi_zcfree_step : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz RFREE_SYM) fc None m (seg_rom psegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ZCFREE) fc None m (seg_rom psegs)).
Proof. intros. unfold Z_ZCFREE. zs. zs. apply evt_done. reflexivity. Qed.

Definition gi_end_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (s : PState) (LB : list block) (S lo B : Z) (m : mem) (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' errv',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ gi_pres LB (bv_unsigned sp) [(S + 48, S + 112)] m m'
    /\ gi_world m' s' LB sp tp B lo errv'
    /\ exists j, rw_cells psegs m' (S + 48) [CB 64 j].

(** inflateEnd(strm) on a stream holding the light inflate state in block [p] at [A]: frees it, Z_OK. *)
Definition gi_end_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (p : bptr) (S A lo B : Z) (errv : word),
  gi_world m s ((p, A, 7176) :: LB) sp tp B lo errv ->
  gi_rep m S A -> strm_in_blk LB S -> S + 112 <= lo ->
  lo <= bv_unsigned sp - GI_END_STACK ->
  a0 = wz S ->
  implM psegs (raw_free p) s (gi_end_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB S lo B m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom psegs)).

Section END.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HFRAME : gi_RHEAP_frame_stmt.
  Hypothesis HBR : gi_RHEAP_block_range_stmt.
  Hypothesis HND : gi_RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : gi_RHEAP_blocks_disjoint_stmt.

  Theorem gi_end_ok : gi_end_stmt.
  Proof.
    unfold gi_end_stmt. intros until errv. intros ENV REP SIB SLO LOSP ->.
    destruct ENV as (HP & AUX & SPB & B63 & STK & CEIL & ERR & TP & MI).
    pose proof alloc_ceiling_range as CR.
    pose proof SIB as (S3f & bS & HbS & HbS1 & HbS2).
    pose proof (HBR _ _ _ bS HP (or_intror HbS)) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (HBR _ _ _ (p, A, 7176) HP (or_introl eq_refl)) as (RA1 & RA2 & RA3 & RA4 & RA5).
    cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5.
    assert (SEP : forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + 7176 <= blk_addr b).
    { intros b Hb. pose proof (HND _ _ _ HP) as ND. cbn [map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
      change (blk_id (p, A, 7176)) with p in NI.
      assert (Hid : blk_id b <> p) by (intros E; apply NI; rewrite <- E; apply in_map; exact Hb).
      destruct (HBD _ _ _ (p, A, 7176) b HP (or_introl eq_refl) (or_intror Hb) (fun E => Hid (eq_sym E))) as [D|D];
        cbn [blk_addr blk_size fst snd] in D; lia. }
    assert (SA : S + 112 <= A \/ A + 7176 <= S) by (destruct (SEP bS HbS); lia).
    destruct REP as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
    unfold GI_END_STACK, RFREE_STACK in LOSP.
    eapply implM_evt; [exact (gi_end_to_free S A jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 lo
                                ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                                STK ltac:(lia) ltac:(lia) ZQ GA ltac:(lia) SLO ltac:(lia) RA1 ltac:(lia) SA MI)|].
    intros ms1 (t0' & t1' & t2' & a0' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & MU1 & WM1 & MI1).
    eapply implM_evt; [exact (gi_zcfree_step (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0' t1' t2' (wz S) s1 a0' (wz A)
                                a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1)|].
    intros ms2 ->.
    assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
    assert (WOK1 : Forall (rclient_write_ok ((p, A, 7176) :: LB)) [(lo, bv_unsigned sp)]) by (constructor; [left; cbn; lia| constructor]).
    pose proof (HFRAME s _ m m1 _ HP MU1 WM1 WOK1) as HP1.
    assert (AUX1 : rauxv_ok m1 B).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold RAUXV_CELL. fw_tac. }
    assert (ERR1 : rw_cells psegs m1 (errno_addr tp) [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1|]. rewrite TP, unsigned_lit by (unfold RATP; lia).
      unfold RATP. disj. }
    assert (ZQ1 : rw_cells psegs m1 (S + 48) (gi_priv A jdt jrs)).
    { eapply rw_cells_transport; [exact ZQ| exact MU1| exact WM1|]. unfold gi_priv. disj. }
    eapply implM_post_evt''.
    { eapply (FREE (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0' t1' t2' (wz S) s1 (wz A) (wz A) a2' a3' a4' a5' a6' a7'
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1 s ((p, A, 7176) :: LB) p A 7176 lo B errv);
        [exact HP1| left; reflexivity| exact AUX1| rewrite E16; lia| rewrite E16; exact STK1| exact CEIL
        | rewrite E16; unfold RFREE_STACK; lia| exact ERR1| exact MI1| exact TP| reflexivity]. }
    intros [] st' ms3 PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MI2 & STK2 & ERR2 & AUX2
                    & HPR2 & EFA & ESO & HP2).
    rewrite (gi_lb_remove_head p A 7176 LB (HND _ _ _ HP)) in HPR2, HP2.
    rewrite E16 in STK2, HPR2.
    replace (ret_pc (wz PC_GIE_RET2)) with (wz PC_GIE_RET2) by (symmetry; apply ret_pc_even; [unfold PC_GIE_RET2; lia| reflexivity]).
    assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
    { apply (rheap_pres_rw_cells LB (bv_unsigned sp + -16) m1 m2 _ _ HPR2 FR). left. lia. }
    assert (ZQ2 : rw_cells psegs m2 (S + 48) (gi_priv A jdt jrs)).
    { apply (rheap_pres_rw_cells LB (bv_unsigned sp + -16) m1 m2 _ _ HPR2 ZQ1). right; right. exists bS. split; [exact HbS|].
      unfold gi_priv. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
    eapply evt_mono; [exact (gi_end_tail S A jdt jrs lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               u3 u4 u5 u6 F fc m2 FR2 STK2 ltac:(lia) ltac:(lia) ZQ2 ltac:(lia) SLO ltac:(lia) MI2)|].
    intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK' & ZJ).
    unfold gi_end_post. exists w0, w1, w2, c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, m', errv.
    split; [reflexivity|]. split; [exact EFA|]. split; [exact ESO|].
    split.
    { intros a Ha Hc Hx.
      assert (HoW1 : outside [(lo, bv_unsigned sp)] a).
      { cbn [outside] in Hx |- *. destruct Hc as [Hc|[Hc|(b & Hb & Hr)]]; [repeat split; lia| repeat split; lia|].
        pose proof (HBR _ _ _ b HP (or_intror Hb)) as (Q1 & Q2 & Q3 & Q4 & Q5). repeat split; lia. }
      assert (E1 : m1 (wa a) = m (wa a)) by (apply MU1; rewrite wa_unsigned by lia; exact HoW1).
      assert (Hc' : rclient_addr LB (bv_unsigned sp + -16) a).
      { destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc]. }
      destruct (HPR2 a Ha Hc') as [E2 W2].
      assert (HoW : outside [(lo, bv_unsigned sp); (S + 48, S + 112)] a).
      { cbn [outside] in Hx, HoW1 |- *. repeat split; tauto. }
      assert (E3 : m' (wa a) = m2 (wa a)) by (apply MU'; rewrite wa_unsigned by lia; exact HoW).
      split; [congruence|]. intros Hw. apply WM'. apply W2. apply WM1. exact Hw. }
    split.
    { unfold gi_world. split.
      { eapply HFRAME; [exact HP2| exact MU'| exact WM'|].
        constructor; [left; cbn; lia|]. constructor; [|constructor].
        right; right. exists bS. split; [exact HbS|]. cbn [fst snd]. lia. }
      split. { eapply rauxv_ok_frame; [exact AUX2| exact MU'| exact WM'|]. unfold RAUXV_CELL. fw_tac. }
      split; [exact SPB|]. split; [exact B63|]. split; [exact STK'|]. split; [exact CEIL|].
      split. { eapply rw_cells_transport; [exact ERR2| exact MU'| exact WM'|]. rewrite TP, unsigned_lit by (unfold RATP; lia).
               unfold RATP. disj. }
      split; [exact TP| exact MI']. }
    exact ZJ.
  Qed.
End END.

End WithCeiling0.
