(*                      (                            , DCOPY;                          ): D17b/DUAU/Tr2/Zd/A_dcRepA.v, the AU
   edition. ROUTE: the 11-15 Both route (port_r4 +             + retarget_r5 of       D17b/Both/DUA/Zd/A_dcRepA.v; 0 REVIEW,
   no value change) builds but is slow (     9 sentences > 2.0 s, worst 10.0 s). The ASan r2 text (placed, = the Both text +
   my speed edits of             the 61 scalar goals three per sentence, one premise per sentence, LiaFastL text-local) was
   relabelled by               r14 (path rewrites 10, AddrA. 6, REVIEW 0); its diff against the Both-route port is ONLY those
   speed hunks + the LiaFastL import / Ltac line + Require layout (same modules). Walk-free (no machine step).
   LITERALS (                   relabel rule;                 ): NONE comes from image data (no string length, table entry or
   .rodata constant). They are: zlib struct sizes / offsets 5968 (deflate_state = AU D6A/DS6a.ds6a_SIZE, = ZdRepA.DS_SIZE_A),
   112 (z_stream) and the z_stream field window [56, 64); the allocator header 32 (ZRepA.hka_hdr ZRepA.HKA_FA); alignments 8 /
   16; byte range 256; layout bounds 2^32 / 2^47 / 2^64.
   Below, the ASan text's header, unchanged:         (ASan arm 12's DCOPY, layer D, r0           ;        's        split, D4 - D5): the copy's representation
   at ZdRepA's form, the ASan twin of unit-d's                                and of ZdCopyU's twin step.
   - (D4) [copy_srep_atA]: from the source's srep_defA_at_hz (pv, struct S, pointers p) and layer A's results at ONE
     memory m (the copy's struct at NS as dc_cells of [dc_copy], dest's z_stream at pd, the four arrays' bytes at
     W / P / H / B, the same as the source's), the copy's srep_defA_at_hz at pd over [dcpy ds b0 bw bp bh bb], pointers
     DSP pd W P H B. Beside U's premises: the five shadow facts (dsk_shA), the blocks / apartness at the ASan forms,
     and [dc_placeA] (dsk_invA's address conjuncts for NS and the four arrays, the stream above the image).
   - (D5) [copy_srep_defA]: the twin level, from the source's DEQs, its ranges4 / legal / sym / RDI facts and (D4)'s
     conclusion at the source's twin (ZdDeqCopyU.DEQs_dcpy, ZdRdiCopyKU.rdi_dcpy; the five block setters keep the
     scalar fields). NEW.
   zlib 1.4 (                 ): the copy state is Api14.deflateCopy14_m's ([A_dcBlit2A.dcpy14A]), no longer
   ZdDeqCopyU.dcpy: window, prev and pending_buf are the fresh grants' bytes with only the source's in-use runs
   copied over them. So
   - (D4) takes the source's five runs (window's first high_water bytes, 2 * dcopy14_prev_n prev bytes, head whole, the
     pending run at pending_out, the sym_next symbol bytes at lit_bufsize) and the copy's four buffers as the walk
     leaves them (A_dcStmt.adcA_ok: the granted bytes jw / jp / jh / jb with the runs written in, A_dcCells.bblit); the
     copy state's oracles are the granted bytes' (ZiInitCellA.bor). It also takes the symbol run's range (dsk_symA of
     the state memory holds), which srep_defA_at_hz does not carry;
   - (D5) holds the copy's DEQ and RDI rows as Section hypotheses (DEQ_DC14, RDI_DC14): the model's oracles and the
     twin's are independent, as at deflateInit2_. Nobody has these rows at 1.4 yet (           ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14 DeflPend DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.   (* model only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcBlitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcBlit2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local (    ): lia := lia_fast below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation bor := ZiInitCellA.bor.
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(* ===================================================================== *)
(** ** dest's z_stream (ZdCopyRep2U.zsrep_copy at zsrepA) *)

Lemma zsrep_copyA : forall (m : mem) (mok : Z -> Z -> Prop) za zf pv pd S NS z z0 z1,
  ZRepA.zsrepA mok za zf m pv S z ->
  rw_cells psegs m pv (zs_cellsA z0 S za zf 0 z1) -> rw_cells psegs m pd (zs_cellsA z0 NS za zf 0 z1) ->
  0 < pd -> pd mod 8 = 0 -> pd + 2^8 <= 2^64 ->
  ZRepA.zsrepA mok za zf m pd NS z.
Proof.
  intros m mok za zf pv pd S NS z z0 z1 ZS SV SD PD0 PD8 PDH.
  pose proof ZS as ZS'.
  destruct ZS' as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5)
                   & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  pose proof SD as SD'. apply zs_cellsA_split in SD'. destruct SD' as (_ & DST & _ & _ & _ & _).
  pose proof SD as (_ & WD). rewrite zs_cellsA_size in WD.
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 64 \/ off + Z.of_nat (cells_size cs) <= 56) -> rw_cells psegs m (pd + off) cs).
  { intros off cs H O1 O2 O3. eapply rwc_shiftA; [exact H| |].
    - intros i Hi. rewrite <- !Z.add_assoc.
      eapply zs_beqA; [exact SV | exact SD | lia | lia | lia | lia | lia | lia].
    - eapply wr_at_subA; [exact WD | lia | lia | lia]. }
  unfold ZRepA.zsrepA.
  split; [exact DST|].
  split; [apply T; [exact C2 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C3 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C4 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C5 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C6 | lia | cbn; lia | cbn; lia]|]. split; [apply T; [exact C7 | lia | cbn; lia | cbn; lia]|].
  split; [apply T; [exact C8 | lia | cbn; lia | cbn; lia]|].
  split; [exists ma; split; [exact Ema | apply T; [exact C9 | lia | cbn; lia | cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          apply T; first [eassumption | lia | cbn; lia]|].
  repeat split; first [assumption | lia].
Qed.

(* ===================================================================== *)
(** ** the copy's DS6a scalars and inline arrays (ZdCopyRep2U.copy_scalars / copy_arrays) *)

(** a field outside the rewritten ones, read in the copy as in the source *)
Lemma cell_from_srcA : forall (m : mem) S NS cs strm pb po win prv hd ld dd bd sb o w v,
  MemRel.cell psegs m (S + o) w v -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m NS (dc_cells (dc_set cs strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= o -> o + Z.of_nat w <= 5968 ->
  (forall i, o <= i < o + Z.of_nat w -> ~ dc_chgA i) -> MemRel.cell psegs m (NS + o) w v.
Proof.
  intros m S NS cs strm pb po win prv hd ld dd bd sb o w v C H H' S0 SH N0 NH O0 OW NC.
  eapply cell_shiftA; [exact C| | lia | lia | lia | lia].
  intros i Hi. rewrite <- !Z.add_assoc.
  eapply dc_beqA; [exact H | exact H' | lia | lia | lia | lia | lia | apply NC; lia].
Qed.

(** projections through the copy's records and setters *)
Ltac cpy_cbnA := cbn [ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex
  ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits
  ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead
  ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc
  ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count
  ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert
  ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid
  set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_gzhead set_window set_prev
  set_pending_buf dcpy14A
  DSLayout.p_strm DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf
  c_strm c_st c_b1 c_pb c_b2 c_po c_pn c_b3 c_ws c_b4 c_win c_b5 c_prv c_hd c_b6 c_hs c_b7 c_ss c_b8 c_ld c_b9 c_dd
  c_b10 c_bd c_b11 c_b12 c_sb c_lb c_sn c_b13 c_ins c_b14 c_hw c_sld c_b15 dc_src dc_copy dc_set].

(** the copy's buffer lengths, before any projection through the copy state is reduced *)
(* matched by syntax, then rewritten with the closed instance: `rewrite ?dcpy14_wlenA` unifies its pattern with every
   arr_len in the goal up to conversion and does not come back (c100: over 60 s on dsizesA) *)
Ltac cpy_lenA :=
  repeat match goal with
  | |- context [arr_len (ds_window (dcpy14A ?ds ?b0 ?bw ?bp ?bh ?bb ?gw ?gp ?gb))] =>
      rewrite (dcpy14_wlenA ds b0 bw bp bh bb gw gp gb)
  | |- context [arr_len (ds_prev (dcpy14A ?ds ?b0 ?bw ?bp ?bh ?bb ?gw ?gp ?gb))] =>
      rewrite (dcpy14_plenA ds b0 bw bp bh bb gw gp gb)
  | |- context [arr_len (ds_pending_buf (dcpy14A ?ds ?b0 ?bw ?bp ?bh ?bb ?gw ?gp ?gb))] =>
      rewrite (dcpy14_blenA ds b0 bw bp bh bb gw gp gb)
  end.

(** one scalar of the copy: a rewritten field from the copy's own cell, any other read as in the source *)
Ltac cpy_fldA NC SC :=
  first
    [ exact I
    | eapply st_C8A; [exact NC | reflexivity | lia | cpy_cbnA; first [reflexivity | f_equal; lia]]
    | eapply st_C4A; [exact NC | reflexivity | lia | cpy_cbnA; first [reflexivity | f_equal; lia]]
    | eapply cell_from_srcA; [eassumption | exact SC | exact NC | lia | lia | lia | lia | lia | cbn; lia
                             | intros ?i ?Hi; unfold dc_chgA; cbn in Hi; lia] ].

Lemma copy_scalarsA : forall (m : mem) S NS p ds gh pd W P H B b0 bw bp bh bb gw gp gb
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
  DS6a.ds6a_scalars m S p (set_gzhead ds gh) ->
  rw_cells psegs m S (dc_cells (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) ->
  rw_cells psegs m NS
    (dc_cells (dc_copy (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) pd NS W P H B)) ->
  0 < S -> S + 5968 <= 2^64 -> 0 < NS -> NS + 5968 <= 2^64 ->
  DS6a.ds6a_scalars m NS (DSLayout.DSP pd W P H B) (set_gzhead (dcpy14A ds b0 bw bp bh bb gw gp gb) gh).
Proof.
  intros m S NS p ds gh pd W P H B b0 bw bp bh bb gw gp gb b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    SRC SC NC S0 SH N0 NH.
  unfold dc_copy in NC.
  unfold DS6a.ds6a_scalars, DS6a.ds6a_vals, DSLayout.dsl_vals, DS6a.ds6a_layout, DSLayout.dsl_layout in SRC |- *.
  cbn [MemRel.fields] in SRC |- *. unfold Segs6a.s6a_segs in SRC |- *.
  repeat match type of SRC with _ /\ _ => let F := fresh "F" in destruct SRC as [F SRC] end.
  repeat match goal with |- _ /\ _ => split end.
  (*           speed edit: the 61 scalar goals three per sentence (was one `all:` sentence, 10.7 s) *)
  1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC.
  1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC.
  1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC.
  1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC. 1-3: cpy_fldA NC SC.
  all: cpy_fldA NC SC.
Qed.

Lemma cells_from_srcA : forall (m : mem) S NS cs strm pb po win prv hd ld dd bd sb o stride w n f,
  MemRel.cells psegs m (S + o) stride w n f -> rw_cells psegs m S (dc_cells cs) ->
  rw_cells psegs m NS (dc_cells (dc_set cs strm pb po win prv hd ld dd bd sb)) ->
  0 <= S -> S + 5968 <= 2^64 -> 0 <= NS -> NS + 5968 <= 2^64 -> 0 <= o -> 0 <= stride -> 0 < n ->
  o + stride * (n - 1) + Z.of_nat w <= 5968 ->
  (forall i, o <= i < o + stride * (n - 1) + Z.of_nat w -> ~ dc_chgA i) -> MemRel.cells psegs m (NS + o) stride w n f.
Proof.
  intros m S NS cs strm pb po win prv hd ld dd bd sb o stride w n f C H H' S0 SH N0 NH O0 St N1 OW NC i Hi.
  replace (NS + o + stride * i) with (NS + (o + stride * i)) by lia.
  eapply cell_from_srcA; [replace (S + (o + stride * i)) with (S + o + stride * i) by lia; exact (C i Hi)
                         | exact H | exact H' | lia | lia | lia | lia | nia | nia | intros j Hj; apply NC; nia].
Qed.

Lemma copy_arraysA : forall (m : mem) S NS cs pd W P H B ds,
  DS6a.ds6a_arrays m S ds -> rw_cells psegs m S (dc_cells cs) -> rw_cells psegs m NS (dc_cells (dc_copy cs pd NS W P H B)) ->
  0 < S -> S + 5968 <= 2^64 -> 0 < NS -> NS + 5968 <= 2^64 -> DS6a.ds6a_arrays m NS ds.
Proof.
  intros m S NS cs pd W P H B ds A SC NC S0 SH N0 NH. unfold dc_copy in NC.
  unfold DS6a.ds6a_arrays, DSLayout.dsl_arrays in A |- *. unfold Segs6a.s6a_segs in A |- *.
  destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split.
  all: eapply cells_from_srcA; [eassumption | exact SC | exact NC | lia | lia | lia | lia | lia | lia | lia | cbn; lia
                               | intros ?i ?Hi; unfold dc_chgA; cbn in Hi; lia].
Qed.

(* ===================================================================== *)
(** ** (D4) the copy's srep_defA_at_hz *)

(** the address conjuncts of ZdRepA.dsk_invA for a struct at NS and arrays at W / P / H / B (the array sizes the
    state's), and the stream at pd above the image, in client memory (layer C: the five grants' AHEAP block facts) *)
Definition dc_placeA (ds : deflate_state) (NS pd W P H B : Z) : Prop :=
  NS mod 16 = 0 /\ AddrAU.img_hi <= NS /\ NS + ZdRepA.DS_SIZE_A <= 2^47 /\ amem_rng NS ZdRepA.DS_SIZE_A
  /\ W mod 16 = 0 /\ AddrAU.img_hi <= W /\ W + arr_len (ds_window ds) <= 2^47 /\ amem_rng W (arr_len (ds_window ds))
  /\ P mod 16 = 0 /\ AddrAU.img_hi <= P /\ P + 2 * arr_len (ds_prev ds) <= 2^47 /\ amem_rng P (2 * arr_len (ds_prev ds))
  /\ H mod 16 = 0 /\ AddrAU.img_hi <= H /\ H + 2 * arr_len (ds_head ds) <= 2^47 /\ amem_rng H (2 * arr_len (ds_head ds))
  /\ B mod 16 = 0 /\ AddrAU.img_hi <= B /\ B + arr_len (ds_pending_buf ds) <= 2^47
  /\ amem_rng B (arr_len (ds_pending_buf ds))
  /\ AddrAU.img_hi <= pd /\ amem_rng pd 112.

(** zlib 1.4. [ds] is the state memory holds at S (the twin); [wsrc] .. [ysrc] the source's five runs; [jw] .. [jb]
    the bytes the four grants held when the allocator handed them out. The copy state's oracles are those bytes'. *)
Lemma copy_srep_atA : forall (m : mem) L L' HA pv pd z ds S p gh NS W P H B (b0 bw bp bh bb : N)
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb,
  ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m L HA pv z ds S p gh ->
  ZdRepA.dsk_symA ds ->
  rw_cells psegs m S (dc_cells (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)) ->
  rw_cells psegs m NS
    (dc_cells (dc_copy (dc_src ds p S (ds_slid ds) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) pd NS W P H B)) ->
  rw_cells psegs m pv (zs_cellsA z0 S ZA0 ZF0 0 z1) -> rw_cells psegs m pd (zs_cellsA z0 NS ZA0 ZF0 0 z1) ->
  rw_cells psegs m (DSLayout.p_window p) [CB (Z.to_nat (ds_high_water ds)) wsrc] ->
  rw_cells psegs m W [CB (Z.to_nat (2 * ds_w_size ds)) (bblit jw 0 wsrc)] ->
  rw_cells psegs m (DSLayout.p_prev p) [CB (Z.to_nat (2 * Api14.dcopy14_prev_n ds)) psrc] ->
  rw_cells psegs m P [CB (Z.to_nat (2 * ds_w_size ds)) (bblit jp 0 psrc)] ->
  rw_cells psegs m (DSLayout.p_head p) [CB (Z.to_nat (2 * ds_hash_size ds)) hsrc] ->
  rw_cells psegs m H [CB (Z.to_nat (2 * ds_hash_size ds)) (bblit jh 0 hsrc)] ->
  rw_cells psegs m (DSLayout.p_pending_buf p + ds_pending_out ds) [CB (Z.to_nat (ds_pending ds)) bsrc] ->
  rw_cells psegs m (DSLayout.p_pending_buf p + ds_lit_bufsize ds) [CB (Z.to_nat (ds_sym_next ds)) ysrc] ->
  rw_cells psegs m B [CB (Z.to_nat (4 * ds_lit_bufsize ds))
                        (bblit (bblit jb (ds_pending_out ds) bsrc) (ds_lit_bufsize ds) ysrc)] ->
  length jw = Z.to_nat (2 * ds_w_size ds) -> length jp = Z.to_nat (2 * ds_w_size ds) ->
  length jh = Z.to_nat (2 * ds_hash_size ds) -> length jb = Z.to_nat (4 * ds_lit_bufsize ds) ->
  0 < pd -> pd mod 8 = 0 -> NS mod 8 = 0 ->
  shz0 psegs m pd 112 -> shz0 psegs m NS 5968 ->
  shz0 psegs m W (2 * ds_w_size ds) -> shz0 psegs m P (2 * ds_w_size ds) ->
  shz0 psegs m H (2 * ds_hash_size ds) -> shz0 psegs m B (4 * ds_lit_bufsize ds) ->
  ZdRepA.dsk_blocksA 32 L' (dcpy14A ds b0 bw bp bh bb (bor jw) (bor jp) (bor jb)) NS (DSLayout.DSP pd W P H B) ->
  ZdRepA.dsk_apartA pd NS (DSLayout.DSP pd W P H B) (dcpy14A ds b0 bw bp bh bb (bor jw) (bor jp) (bor jb)) ->
  dc_placeA ds NS pd W P H B ->
  ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m L' HA pd z (dcpy14A ds b0 bw bp bh bb (bor jw) (bor jp) (bor jb)) NS
    (DSLayout.DSP pd W P H B) gh.
Proof.
  intros m L L' HA pv pd z ds S p gh NS W P H B b0 bw bp bh bb b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    z0 z1 wsrc psrc hsrc bsrc ysrc jw jp jh jb
    SR SY SC NC ZV ZD WS WD PS PD HS HD BS YS BD LW LP LH LB PD0 PD8 NS8 ZPD ZNS ZW ZP ZH ZB BLK APT PLC.
  pose proof SR as (ZS & PSTRM & S0 & S8 & SH & GZ & SCAL & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK0 & WR & AP & INV
                    & SHA).
  unfold ZdRepA.dsizesA in DSZ.
  destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  pose proof PLC as PLC'.
  unfold dc_placeA in PLC'. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in PLC'.
  rewrite DZ10, DZ11, DZ13 in PLC'.
  destruct PLC' as (PL1 & PL2 & PL3 & PL4 & PL5 & PL6 & PL7 & PL8 & PL9 & PL10 & PL11 & PL12 & PL13 & PL14 & PL15 & PL16
                    & PL17 & PL18 & PL19 & PL20 & PL21 & PL22).
  (* the source's model facts and its four arrays' client ranges *)
  pose proof INV as INV'. unfold ZdRepA.dsk_invA in INV'.
  destruct INV' as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & _ & _ & _ & _ & _ & _ & _ & AMW & _ & _ & _ & AMP
                    & _ & _ & _ & AMH & _ & _ & _ & AMB & _ & _ & I32 & I33).
  rewrite DZ10 in AMW. rewrite DZ11 in AMP. rewrite DZ13 in AMB.
  unfold amem_rng, HIGHMEM_LO, SHB in AMW, AMP, AMH, AMB.
  destruct SY as (SY1 & SY2). pose proof RG as (_ & RGp & _).
  pose proof (proj2 NC) as WNS. rewrite dc_cells_sizeZA in WNS.
  assert (NS0 : 0 < NS) by lia.
  assert (PDH : pd + 2^8 <= 2^64) by (unfold amem_rng, HIGHMEM_LO, SHB in PL22; lia).
  assert (WS2 : 0 < 2 ^ ds_w_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits ds) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits ds - 1)) by (apply Z.pow_pos_nonneg; lia).
  pose proof (prev_n_rangeA ds ltac:(lia)) as PN.
  unfold ZdRepA.srep_defA_at_hz.
  split; [exact (zsrep_copyA m _ _ _ pv pd S NS z z0 z1 ZS ZV ZD PD0 PD8 PDH)|].
  split; [reflexivity|].
  split; [exact NS0|]. split; [exact NS8|]. split; [lia|].
  split; [exact GZ|].
  split; [eapply copy_scalarsA; [exact SCAL | exact SC | exact NC | lia | lia | lia | lia]|].
  split; [eapply copy_arraysA; [exact ARR | exact SC | exact NC | lia | lia | lia | lia]|].
  split; [exact TL|]. split; [exact RG|].
  split; [unfold ZdRepA.dsizesA; cpy_lenA; cpy_cbnA; repeat split; first [assumption | lia]|].
  (* the copy's window and pending_buf hold bytes: the source's, or the grant's own *)
  split.
  { destruct DB as [DBw DBb]. unfold ZdRepA.dsk_bytesA. split.
    - rewrite dcpy14_windowA.
      refine (blit_rangeA (fun v => 0 <= v < 256) _ _ _ _ _ _ _);
        [intros i _; cbv beta; apply blk_bytes_rangeA | exact DBw | unfold blk_bytes; rewrite arr_len_init; lia].
    - rewrite dcpy14_pendA.
      (*           speed edit: the outer refine's three goals one sentence each (was one bracket list) *)
      refine (blit_rangeA (fun v => 0 <= v < 256) _ _ _ _ _ _ _).
      1: refine (blit_rangeA (fun v => 0 <= v < 256) _ _ _ _ _ _ _);
           [intros i _; cbv beta; apply blk_bytes_rangeA | exact DBb | unfold blk_bytes; rewrite arr_len_init; lia].
      1: exact DBb.
      1: rewrite arr_len_blit; unfold blk_bytes; rewrite arr_len_init; lia. }
  (* the four arrays: the source's runs over the grants' bytes; head whole *)
  destruct (cb_boundsA _ _ _ _ WD ltac:(lia)) as (WD0 & WD1).
  destruct (cb_boundsA _ _ _ _ PD ltac:(lia)) as (PD0' & PD1).
  destruct (cb_boundsA _ _ _ _ HS ltac:(lia)) as (HS0 & HS1). destruct (cb_boundsA _ _ _ _ HD ltac:(lia)) as (HD0 & HD1).
  destruct (cb_boundsA _ _ _ _ BD ltac:(lia)) as (BD0 & BD1).
  split.
  { unfold DS6a.ds6a_windowA. rewrite dcpy14_wlenA, dcpy14_windowA. cbn [DSLayout.p_window].
    unfold DS6a.ds6a_windowA in WA. rewrite DZ10 in WA.
    eapply (blit8_cellsA m W (DSLayout.p_window p) (Z.to_nat (2 * ds_w_size ds)) (2 * ds_w_size ds) (ds_window ds) 0
              (ds_high_water ds) jw wsrc WA).
    (*           speed edit: one sentence per premise, in order (was one bracket list of eight lias) *)
    1: rewrite Z.add_0_r; exact WS. 1: exact WD. 1: exact LW.
    (* Z.of_nat (Z.to_nat _) = _ : lia_fast's xlia does not see through Z.to_nat, its fallback zifies the whole context *)
    1: first [rewrite Z2Nat.id by lia; lia | lia].
    1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. }
  split.
  { unfold DS6a.ds6a_prevA. rewrite dcpy14_plenA, dcpy14_prevA. cbn [DSLayout.p_prev].
    unfold DS6a.ds6a_prevA in PA. rewrite DZ11 in PA.
    eapply (blit16_cellsA m P (DSLayout.p_prev p) (Z.to_nat (2 * ds_w_size ds)) (ds_w_size ds) (ds_prev ds)
              (Api14.dcopy14_prev_n ds) jp psrc PA).
    1: exact PS. 1: exact PD. 1: exact LP.
    1: first [rewrite Z2Nat.id by lia; lia | lia].
    1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. }
  split.
  { unfold DS6a.ds6a_headA. cpy_cbnA.
    rewrite (bblit_wholeA jh hsrc) in HD by (rewrite (cb_lenA _ _ _ _ HS); symmetry; exact LH).
    eapply arr_copyA.
    1: exact HA'. 1: exact HS. 1: exact HD. 1: lia. 1: rewrite Z2Nat.id by lia; lia. 1: lia.
    1: rewrite Z2Nat.id by lia; lia. 1: lia. 1: right; rewrite Z2Nat.id by lia; lia. }
  split.
  { unfold DS6a.ds6a_pendA. rewrite dcpy14_blenA, dcpy14_pendA. cbn [DSLayout.p_pending_buf].
    unfold DS6a.ds6a_pendA in PB. rewrite DZ13 in PB.
    replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in PB by lia.
    replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) by lia.
    eapply (blit8x2_cellsA m B (DSLayout.p_pending_buf p) (Z.to_nat (4 * ds_lit_bufsize ds)) (ds_lit_bufsize ds * 4)
              (ds_pending_buf ds) (ds_pending_out ds) (ds_pending ds) (ds_lit_bufsize ds) (ds_sym_next ds) jb bsrc ysrc
              PB).
    1: exact BS. 1: exact YS. 1: exact BD. 1: exact LB.
    1: first [rewrite Z2Nat.id by lia; lia | lia].
    1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. 1: lia. }
  split; [exact BLK|].
  (* writable: the struct, the arrays, dest's z_stream *)
  split.
  { unfold ZdRepA.dsk_wrA. cpy_lenA. cpy_cbnA. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
    pose proof (proj2 WD) as W1. pose proof (proj2 PD) as W2. pose proof (proj2 HD) as W3. pose proof (proj2 BD) as W4.
    pose proof (proj2 ZD) as W5. rewrite zs_cellsA_size in W5.
    cbn [cells_size csize] in W1, W2, W3, W4.
    rewrite Nat.add_0_r, Z2Nat.id in W1 by lia. rewrite Nat.add_0_r, Z2Nat.id in W2 by lia.
    rewrite Nat.add_0_r, Z2Nat.id in W3 by lia. rewrite Nat.add_0_r, Z2Nat.id in W4 by lia.
    refine (conj WNS (conj W1 (conj W2 (conj _ (conj W4 W5))))).
    replace (2 * arr_len (ds_head ds)) with (2 * ds_hash_size ds) by (rewrite DZ12; reflexivity). exact W3. }
  split; [exact APT|].
  (* dsk_invA: the model's invariants of the source, the copy's addresses (dc_placeA) *)
  split.
  { unfold ZdRepA.dsk_invA. cpy_lenA. cpy_cbnA. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
    repeat (split; [first [assumption | lia]|]). first [assumption | lia]. }
  (* dsk_shA: the five shadow facts *)
  unfold ZdRepA.dsk_shA. cpy_lenA. cpy_cbnA. unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE.
  split; [exact ZPD|]. split; [exact ZNS|]. split; [exact ZW|]. split; [exact ZP|].
  split; [replace (2 * arr_len (ds_head ds)) with (2 * ds_hash_size ds) by (rewrite DZ12; reflexivity); exact ZH|].
  exact ZB.
Qed.

(* ===================================================================== *)
(** ** (D5) the twin level: srep_defA of the copy model state *)

(** zlib 1.4: the copy's three rows, word for word DU/Zd/ZdCopyClosedU's DEQ_DC14_row / RDI_DC14_row / PH_DEQ_row
    (ZdCopyU.copy_ok's Section hypotheses), over the model's copy DeflPend.dcpy14 (dcpy14A is its let-chain word for
    word, so the two convert). Both copy rows take DeflPend.PH of the source's model state as a named premise and
    DeflPend.DREL_dcpy14's seven ranges, in its order (            's              ); PH_DEQ is the flip's row. They
    are written out here, not cited, so that this chain does not stand on the U walk's text.                    *)
Definition DEQ_DC14_rowA : Prop :=
  forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb', ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1 ->
    0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
    0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
    0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
    ZdDeqU.DEQs (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Definition RDI_DC14_rowA : Prop :=
  forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
Definition PH_DEQ_rowA : Prop := forall s1 s2, ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1.

(** the seven ranges of the model state the copy rows take (DeflPend.DREL_dcpy14's premises, in its order) *)
Definition dc14_rangesA (ds : deflate_state) : Prop :=
  0 < ds_w_size ds /\ 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 /\ 0 <= ds_high_water ds <= 2 * ds_w_size ds
  /\ 0 <= ds_pending_out ds /\ ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds
  /\ 0 <= ds_lit_bufsize ds /\ ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds.

(** the twin's fields those ranges speak of are the model state's (DeflateDeq.dcoreq; as ZdCopyU.dcu_deq_more) *)
Lemma deq_moreA : forall s t, ZdDeqU.DEQs s t ->
  ds_w_size t = ds_w_size s /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_sym_next t = ds_sym_next s
  /\ ds_pending_out t = ds_pending_out s /\ ds_pending t = ds_pending s /\ ds_high_water t = ds_high_water s
  /\ ds_strstart t = ds_strstart s /\ ds_insert t = ds_insert s.
Proof.
  intros s t (DR & _). unfold DeflateDeq.DREL, DeflateDeq.DRELh, DeflateDeq.dcoreq in DR. destruct DR as (C & _).
  injection C; intros; repeat split; congruence.
Qed.

Lemma dc14_ranges_twinA : forall s t, ZdDeqU.DEQs s t -> dc14_rangesA t -> dc14_rangesA s.
Proof.
  intros s t DQ R. destruct (deq_moreA s t DQ) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  unfold dc14_rangesA in *. rewrite E1, E2, E3, E4, E5, E6, E7, E8 in R. exact R.
Qed.

Section Twin.

Hypothesis DEQ_DC14 : DEQ_DC14_rowA.
Hypothesis RDI_DC14 : RDI_DC14_rowA.
Hypothesis PH_DEQ : PH_DEQ_rowA.

Lemma copy_srep_defA : forall (m : mem) L' HA pd z ds ds' (b0 bw bp bh bb : N) gw gp gb gw' gp' gb',
  ZdDeqU.DEQs ds ds' -> ZdRepA.dsk_ranges4A ds -> ZdRepA.dsk_legalA ds -> ZdRepA.dsk_symA ds ->
  ZdRdiDefU.dsk_rdi ds z -> dc14_rangesA ds ->
  (exists NS p' gh,
     ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m L' HA pd z (dcpy14A ds' b0 bw bp bh bb gw' gp' gb') NS p' gh) ->
  ZdRepA.srep_defA m L' HA pd z (dcpy14A ds b0 bw bp bh bb gw gp gb).
Proof.
  intros m L' HA pd z ds ds' b0 bw bp bh bb gw gp gb gw' gp' gb' DQ R4 LG SY RD
    (RD1 & RD2 & RD3 & RD4 & RD5 & RD6 & RD7) (NS & p' & gh & AT).
  pose proof (PH_DEQ ds ds' DQ) as PHs.
  unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz.
  change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32.
  exists (dcpy14A ds' b0 bw bp bh bb gw' gp' gb').
  split; [exact (DEQ_DC14 ds ds' b0 bw bp bh bb gw gp gb gw' gp' gb' DQ PHs RD1 RD2 RD3 RD4 RD5 RD6 RD7)|].
  split; [| split; [exact R4 | split; [exact LG | split; [exact SY
            | exact (RDI_DC14 ds z b0 bw bp bh bb gw gp gb RD PHs RD1 RD2 RD3 RD4 RD5 RD6 RD7)]]]].
  exists NS, p', gh. exact AT.
Qed.

End Twin.
