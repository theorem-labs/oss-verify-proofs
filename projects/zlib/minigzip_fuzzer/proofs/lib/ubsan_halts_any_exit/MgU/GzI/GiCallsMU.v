(** * MgU.GzI.GiCallsMU — inflateInit2(strm, 31) and inflateEnd as calls on gzio_fuzzer's image, over the moved
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    [MgU/GzI/GiCallsMU, zlib 1.4:        2026-11-12.  GzI/GiCalls (union u5's 1.4 text) ported to minigzip's UBSan
     image MU by                       , the rules of        's                      (psegs -> usegs, MU's
     pcs and addresses, the image bound 0x42000, the MU stream relation GzI/IInstRU / IInstRUi for
     IInstRS / IInstRSi); hand edits for UBSan's checks are marked (* MU: *).]
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
    allocator kit

    The callee contracts gz_look and gzclose_r need (step c4), in the shape of submission 5's
    [P.Zlib_iface.inflateInit_stmt] / [P.Zc_iface.inflateEnd_stmtX], with the world reduced to what the
    allocator kit's [MallocP.RMalloc_iface.rmalloc_stmt] / [rfree_stmt] read ([gi_world]) and the stream in
    a heap block (the gz_state's) instead of on the stack:
    - [gi_init2_ok]: inflateInit2_(strm, 31, "1.4", 112) refines [raw_malloc 7176] (zlib 1.4); on success the
      stream holds the light inflate state [GzI.GiEndMU.gi_rep] in the new block and returns Z_OK, else
      Z_MEM_ERROR with the stream's public part kept;
    - [gi_end_ok]: inflateEnd on such a stream refines [raw_free p] and returns Z_OK.
    The machine segments are [GzI.GiInit2] / [GzI.GiEnd]; [gi_recast] cuts a fresh 7160-byte block the
    way the inflate state's fields lie.

    [MgU/GzI/GiCallsMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/GiCalls ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Tac Image ZBridge SysStep ITree Nodes Arr Frame Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prog Monad MI_Kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU GiInit2MU GiEndMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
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

Lemma gi_cb8 : forall m A pre post bs, rw_cells usegs m A (pre ++ CB 8 bs :: post) ->
  rw_cells usegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gi_le8_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
Lemma gi_cb4 : forall m A pre post bs, rw_cells usegs m A (pre ++ CB 4 bs :: post) ->
  rw_cells usegs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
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
  rw_cells usegs m A [CB (Z.to_nat 7160) junk] ->
  exists v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144
         vT vwas padT,
    rw_cells usegs m A (gi_rawA v0 v8 v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v72 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144)
    /\ rw_cells usegs m (A + 7144) [C8 vT; C4 vwas; CB 4 padT].
Proof.
  (* 1.3.1's 7160-byte cut, as at 1.3.1 (the relocation pass had moved two of its constants only); unused at 1.4,
     where [GiInit2MU.gi2_block] takes the 7176-byte block whole *)
  intros m A junk H.
  apply (rw_cells_split_CB usegs m A [] (Z.to_nat 7160) junk []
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
  RHEAP s LB m /\ rauxv_ok m B /\ bv_unsigned sp <= B /\ B < 2^63 /\ stk usegs m lo (bv_unsigned sp)
  /\ alloc_ceiling <= lo /\ rw_cells usegs m (errno_addr tp) [C4 errv] /\ tp = wz RATP /\ mem_inv usegs m.

(** The instance facts about the heap representation submission 5 proves (P.Drv_kit). *)
Definition gi_RHEAP_frame_stmt : Prop := forall s LB m m' W,
  RHEAP s LB m -> munch W m m' -> wmono usegs m m' -> Forall (rclient_write_ok LB) W -> RHEAP s LB m'.
Definition gi_RHEAP_blocks_nodup_stmt : Prop := forall s LB m, RHEAP s LB m -> List.NoDup (map blk_id LB).
Definition gi_RHEAP_blocks_disjoint_stmt : Prop := forall s LB m b1 b2,
  RHEAP s LB m -> In b1 LB -> In b2 LB -> blk_id b1 <> blk_id b2 ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.

(** The client's memory outside [X] is unchanged (submission 5's [lx_pres]). *)
Definition gi_pres (LB : list block) (SP : Z) (X : list (Z * Z)) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> outside X a ->
    m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None).

Definition GI_INIT2_STACK : Z := 128 + RMALLOC_STACK.
Definition GI_END_STACK : Z := 64 + RFREE_STACK.

(** The stream [S] lies in one of the client's blocks. *)
Definition strm_in_blk (LB : list block) (S : Z) : Prop :=
  (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= S /\ exists b, In b LB /\ blk_addr b <= S /\ S + 112 <= blk_addr b + blk_size b.

Definition gi_init2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (m : mem)
    (r : option bptr) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' errv',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ gi_pres LB (bv_unsigned sp) [(S, S + 112)] m m'
    /\ match r with
       | Some p => exists A,
           a0 = wz 0 /\ gi_world m' s' ((p, A, 7176) :: LB) sp tp B lo errv'
           /\ rblock_range A 7176 /\ (raddr_exposed s 7176 -> A = ptr_addr s' p)
           /\ rw_cells usegs m' S (gi_pub ni ai 0 no ao 0 p1 p2) /\ gi_rep m' S A
       | None =>
           a0 = wz (-4) /\ gi_world m' s' LB sp tp B lo errv'
           /\ rw_cells usegs m' S (gi_pub ni ai ti no ao to p1 p2) /\ exists j, rw_cells usegs m' (S + 48) [CB 64 j]
       end.

(** inflateInit2_(strm, 31, "1.4", 112) with zalloc / zfree / opaque NULL (as gz_look sets them).  At 1.4 the
    default zalloc / zfree are computed pc-relative (no GOT read) and the state is 7176 bytes. *)
Definition gi_init2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
         (lo B : Z) (errv : word),
  gi_world m s LB sp tp B lo errv ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  strm_in_blk LB S -> S + 112 <= lo ->
  lo <= bv_unsigned sp - GI_INIT2_STACK ->
  a0 = wz S -> a1 = wz 31 -> a2 = wz A_ZVERSION_GZ -> a3 = wz GI_ZS_SIZE ->
  implM usegs (raw_malloc 7176) s
        (gi_init2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB S ni ai ti no ao to p1 p2 lo B m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz GI_INFLATEINIT2_) fc None m (seg_rom usegs)).

Definition gi_RHEAP_block_range_stmt : Prop := forall s LB m b, RHEAP s LB m -> In b LB -> rblock_range (blk_addr b) (blk_size b).

(** [P.F_fwrite.implM_post_evt''] (that file is compress_fuzzer's). *)
Lemma gi_impl_post_evt : forall {R} (t : itree node R) (Q Q' : R -> machine_state -> Prop) ms,
  impl usegs (at_node usegs) t Q ms -> (forall r ms', Q r ms' -> evt usegs (Q' r) ms') ->
  impl usegs (at_node usegs) t Q' ms.
Proof.
  (* with or without gzio's Pick constructor (patches/100-Lib-ITree.patch): one alternative per case *)
  induction t; intros Q Q' ms Ht HQ; cbn in *.
  all: first
    [ eapply evt_cut; [exact Ht|]; intros ms' H'; apply HQ; exact H'
    | eapply evt_mono; [exact Ht|]; intros ms1 [Hat Hk]; split; [exact Hat|]; intros rsp; eauto
    | destruct Ht as [bs Ht']; exists bs; eauto ].
Qed.
Lemma implM_post_evt'' : forall {St A} (c : M St A) s Q Q' ms,
  implM usegs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt usegs (Q' a s') ms') ->
  implM usegs c s Q' ms.
Proof.
  intros St A c s Q Q' ms H HQ. unfold implM in *. eapply gi_impl_post_evt; [exact H|].
  intros [|[a s']] ms' H'; cbn in *; [apply evt_done; exact I| apply HQ; exact H'].
Qed.

Ltac disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.
Ltac fw_tac := repeat (apply Forall_cons; [cbn [fst snd]; split; lia|]); apply Forall_nil.

(* MU: Section INIT cut: the light model's inflateInit2_ / inflateEnd contracts; the IRealS chain uses only this file's helpers *)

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
  evt usegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (wz RFREE_SYM) fc None m (seg_rom usegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ZCFREE) fc None m (seg_rom usegs)).
Proof. intros. unfold Z_ZCFREE. zs. zs. apply evt_done. reflexivity. Qed.

Definition gi_end_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (s : PState) (LB : list block) (S lo B : Z) (m : mem) (r : unit) (s' : PState) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' errv',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
    /\ gi_pres LB (bv_unsigned sp) [(S + 48, S + 112)] m m'
    /\ gi_world m' s' LB sp tp B lo errv'
    /\ exists j, rw_cells usegs m' (S + 48) [CB 64 j].

(** inflateEnd(strm) on a stream holding the light inflate state in block [p] at [A]: frees it, Z_OK. *)
Definition gi_end_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (p : bptr) (S A lo B : Z) (errv : word),
  gi_world m s ((p, A, 7176) :: LB) sp tp B lo errv ->
  gi_rep m S A -> strm_in_blk LB S -> S + 112 <= lo ->
  lo <= bv_unsigned sp - GI_END_STACK ->
  a0 = wz S ->
  implM usegs (raw_free p) s (gi_end_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB S lo B m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEEND) fc None m (seg_rom usegs)).

(* MU: Section END cut: the light model's inflateInit2_ / inflateEnd contracts; the IRealS chain uses only this file's helpers *)

End WithCeiling0.
