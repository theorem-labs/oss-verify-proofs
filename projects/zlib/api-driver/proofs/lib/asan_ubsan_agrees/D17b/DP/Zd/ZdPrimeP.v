(*         (Part D, ZD_P_SMALLS,           ): ZdStmt2DP.deflatePrime_stmtP for ZdRepP.srep_def0, the twin of
   DU/Zd/ZdPrimeU (            's;                           +             ): ZdPrimeRawP's walks (entry and checks,
   the loop's trip, the return: the plain build's 64-byte frame and loop registers), _tr_flush_bits through        's
   D6P/TrFlushBits6p contract, and the model (DeflateApi2.deflatePrime_m: at most two trips). srep_at is moved by
   ZdUpdP.srep_at_upd. ZdLiftP carries the theorem to the twin srep_def. NEW. *)
(* zlib 1.4 (                 ): the statement names Api14.deflatePrime14_m and the walk is ZdPrimeRawP's 1.4 one.
   The statement gives pending = 0 on a checked state, so: the model's pend_to_start is `set_pending_out _ 0` (pts0),
   the walk's pending move only stores pending_out := pending_buf (dp_pend0; srep_at moves to that state), and the
   new room test `pending_buf_size - pending < (bi_valid + bits) >> 3` cannot fail (at most 4 against a buffer of at
   least 4 bytes), so there is no room-refused branch any more. The loop is 1.3.1's, from the moved state.
   New model lemmas: pts0, dpm14_bad, dpm14_bits, dpm14_ok (the 1.3.1 ones stay). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BitsModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel BitsLib SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TreesApi6p TrFlushBits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdRepP ZdFrameP ZdSmallP ZdUpdP ZdBrP ZdPrimeRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdPrimeRawU.   (* image free: dp_shr3_range, by its qualified name *)
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Module OH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
#[local] Abbreviation mem := (word -> option byte).

(*               (G08 speed,     ; proofs only, every statement unchanged; the method of my ZdInitRsP         , helper names
   suffixed _p): the 60-field splits by fields_upd_all_p (one cbn for the 60 per-field implications) and the write set's
   GAPS (one disjointness fact per gap, one closed boolean per field) *)
Lemma dfrom_sub_p : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap_p : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_p; [exact D | lia | lia].
Qed.
Fixpoint fupd_all_p (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') /\ fupd_all_p m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all_p : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> fupd_all_p m m' A L vs vs' -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_p] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_p _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.

(* ===================================================================== *)
(** ** the model: one trip of deflatePrime's loop, and the loop as at most two trips *)

Definition dp_put (s : deflate_state) (bits : Z) : Z :=
  if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s.

Definition dp_mid (s : deflate_state) (bits value : Z) : deflate_state :=
  set_bi_valid
    (set_bi_buf s (Z.lor (ds_bi_buf s) (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 (dp_put s bits) - 1)) (ds_bi_valid s)))))
    (ds_bi_valid s + dp_put s bits).

Definition dp_step (s : deflate_state) (bits value : Z) : deflate_state := tr_flush_bits (dp_mid s bits value).

Lemma dp_loop_S : forall f s bits value,
  deflatePrime_loop (S f) s bits value
  = if bits - dp_put s bits =? 0 then dp_step s bits value
    else deflatePrime_loop f (dp_step s bits value) (bits - dp_put s bits) (Z.shiftr value (dp_put s bits)).
Proof. reflexivity. Qed.

(** _tr_flush_bits (bi_flush) by its three cases *)
Lemma flush_cases : forall s,
  (ds_bi_valid s = 16 /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_short s (ds_bi_buf s)) 0) 0)
  \/ (8 <= ds_bi_valid s < 16
      /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte s (ds_bi_buf s)) (Z.shiftr (ds_bi_buf s) 8)) (ds_bi_valid s - 8))
  \/ (ds_bi_valid s < 8 /\ tr_flush_bits s = s)
  \/ (16 < ds_bi_valid s).
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E]; [left; split; [exact E | reflexivity]|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L].
  - destruct (Z_lt_ge_dec (ds_bi_valid s) 16) as [H|H]; [right; left; split; [lia | reflexivity]|].
    right; right; right. lia.
  - right; right; left. split; [lia | reflexivity].
Qed.

(** what _tr_flush_bits keeps and moves (bi_valid in [0, 16], bi_buf a u16): pending grows by at most 2, bi_buf / bi_valid
    stay in range (a full buffer empties), the pending buffer keeps its length and its bytes *)
Lemma flush_inv : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 ->
  let d := tr_flush_bits s in
  ds_status d = ds_status s /\ ds_wrap d = ds_wrap s /\ ds_level d = ds_level s /\ ds_pending_out d = ds_pending_out s
  /\ ds_strstart d = ds_strstart s /\ ds_lookahead d = ds_lookahead s /\ ds_window_size d = ds_window_size s
  /\ ds_high_water d = ds_high_water s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_w_bits d = ds_w_bits s /\ ds_hash_bits d = ds_hash_bits s /\ ds_w_size d = ds_w_size s /\ ds_w_mask d = ds_w_mask s
  /\ ds_hash_size d = ds_hash_size s /\ ds_hash_mask d = ds_hash_mask s /\ ds_hash_shift d = ds_hash_shift s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_window d = ds_window s /\ ds_prev d = ds_prev s /\ ds_head d = ds_head s
  /\ arr_len (ds_pending_buf d) = arr_len (ds_pending_buf s) /\ ds_gzhead d = ds_gzhead s
  /\ ds_self_blk d = ds_self_blk s /\ ds_window_blk d = ds_window_blk s /\ ds_prev_blk d = ds_prev_blk s
  /\ ds_head_blk d = ds_head_blk s /\ ds_pending_buf_blk d = ds_pending_buf_blk s
  /\ ds_pending s <= ds_pending d <= ds_pending s + 2
  /\ 0 <= ds_bi_valid d <= 16 /\ (ds_bi_valid s = 16 -> ds_bi_valid d = 0) /\ 0 <= ds_bi_buf d < 2^16
  /\ ((forall i, 0 <= i < arr_len (ds_pending_buf s) -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
      forall i, 0 <= i < arr_len (ds_pending_buf d) -> 0 <= arr_get (ds_pending_buf d) i < 256).
Proof.
  intros s BV BB. cbv zeta.
  assert (W8 : forall c, 0 <= wrap8 c < 256) by (intros c; rewrite BitsModel.wrap8_mod'; apply Z.mod_pos_bound; lia).
  assert (PB : forall (a : arr) k c, (forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256) ->
                 forall i, 0 <= i < arr_len (arr_set a k (wrap8 c)) -> 0 <= arr_get (arr_set a k (wrap8 c)) i < 256).
  { intros a k c H i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
    destruct ((k =? i) && arr_inb a k)%bool; [apply W8 | apply H; exact Hi]. }
  destruct (flush_cases s) as [(E & ->)|[(E & ->)|[(E & ->)|E]]]; [| | |lia].
  - unfold put_short, put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    intros H. apply PB. apply PB. exact H.
  - unfold put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    + rewrite Z.shiftr_div_pow2 by lia. apply Z.div_pos; lia.
    + rewrite Z.shiftr_div_pow2 by lia. apply (Z.le_lt_trans _ (ds_bi_buf s / 2^0)).
      * apply Z.div_le_compat_l; [lia | split; [lia | apply Z.pow_le_mono_r; lia]].
      * rewrite Z.pow_0_r, Z.div_1_r. lia.
    + intros H. apply PB. exact H.
  - repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia.
    intros H. exact H.
Qed.

(** r14b: _tr_flush_bits keeps insert *)
Lemma flush_insert : forall s, ds_insert (tr_flush_bits s) = ds_insert s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma lor16 : forall a b, 0 <= a < 2^16 -> 0 <= b < 2^16 -> 0 <= Z.lor a b < 2^16.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  assert (E : Z.shiftr (Z.lor a b) 16 = 0).
  { rewrite Z.shiftr_lor, !Z.shiftr_div_pow2 by lia. rewrite (Z.div_small a), (Z.div_small b) by lia. reflexivity. }
  rewrite Z.shiftr_div_pow2 in E by lia.
  pose proof (Z.mod_pos_bound (Z.lor a b) (2^16) ltac:(lia)). pose proof (Z.div_mod (Z.lor a b) (2^16) ltac:(lia)). lia.
Qed.

Lemma dp_put_range : forall s bits, 0 <= ds_bi_valid s <= 16 -> 0 <= bits ->
  0 <= dp_put s bits <= Buf_size - ds_bi_valid s /\ dp_put s bits <= bits.
Proof. intros s bits H1 H2. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid s)); lia. Qed.

(** one trip keeps srep_def's model invariants (from pending room for the two bytes a flush may add) *)
Lemma dp_step_inv : forall X S p bits value,
  dsk_ranges X -> dsizesP X -> dsk_bytes X -> dsk_inv X S p ->
  0 <= bits <= 16 -> ds_pending_out X + ds_pending X + 2 <= ds_pending_buf_size X ->
  let X' := dp_step X bits value in
  dsk_ranges X' /\ dsizesP X' /\ dsk_bytes X' /\ dsk_inv X' S p
  /\ ds_gzhead X' = ds_gzhead X /\ ds_window X' = ds_window X /\ ds_prev X' = ds_prev X /\ ds_head X' = ds_head X
  /\ arr_len (ds_pending_buf X') = arr_len (ds_pending_buf X)
  /\ ds_self_blk X' = ds_self_blk X /\ ds_window_blk X' = ds_window_blk X /\ ds_prev_blk X' = ds_prev_blk X
  /\ ds_head_blk X' = ds_head_blk X /\ ds_pending_buf_blk X' = ds_pending_buf_blk X
  /\ ds_pending X' <= ds_pending X + 2 /\ ds_pending_out X' = ds_pending_out X
  /\ ds_pending_buf_size X' = ds_pending_buf_size X /\ ds_lit_bufsize X' = ds_lit_bufsize X /\ ds_status X' = ds_status X
  /\ (ds_bi_valid X + dp_put X bits = 16 -> ds_bi_valid X' = 0).
Proof.
  intros X S p bits value RG DZ DB DI BR ROOM. cbv zeta. unfold dp_step.
  pose proof DI as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                    & IB & BU & HWR).
  destruct (dp_put_range X bits ltac:(lia) ltac:(lia)) as (PR1 & PR2). unfold Buf_size in PR1.
  assert (BVM : 0 <= ds_bi_valid (dp_mid X bits value) <= 16) by (cbn [ds_bi_valid dp_mid set_bi_valid]; lia).
  assert (BBM : 0 <= ds_bi_buf (dp_mid X bits value) < 2^16).
  { cbn [ds_bi_buf dp_mid set_bi_valid set_bi_buf]. apply lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  destruct (flush_inv (dp_mid X bits value) BVM BBM)
    as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20
        & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32).
  cbn [dp_mid set_bi_valid set_bi_buf ds_status ds_wrap ds_level ds_pending_out ds_strstart ds_lookahead ds_window_size
       ds_high_water ds_pending_buf_size ds_w_bits ds_hash_bits ds_w_size ds_w_mask ds_hash_size ds_hash_mask ds_hash_shift
       ds_lit_bufsize ds_window ds_prev ds_head ds_pending_buf ds_gzhead ds_self_blk ds_window_blk ds_prev_blk ds_head_blk
       ds_pending_buf_blk ds_pending ds_bi_valid ds_bi_buf] in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15,
       F16, F17, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F28, F29, F30, F32.
  assert (FIN : ds_insert (tr_flush_bits (dp_mid X bits value)) = ds_insert X)
    by (rewrite flush_insert; reflexivity).   (* r14b *)
  set (X' := tr_flush_bits (dp_mid X bits value)) in *.
  (* r14: DI's five outside-image disjunctions, left in sight, multiply every lia below (248 s): drop DI, hide them *)
  clear DI.
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ id ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end.
  unfold dsk_ranges, dsizesP, dsk_bytes, dsk_inv in *.
  rewrite F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19, F20, F21, F22, F23, F24, F25,
    F26, F27, FIN.
  destruct DB as (DBW & DBP).
  repeat match goal with |- _ /\ _ => split end;
    first [assumption | reflexivity | match goal with H : _ /\ id ?D |- ?D => exact (proj2 H) end | lia | idtac].
  intros i Hi. apply F32; [exact DBP | rewrite F21; exact Hi].
Qed.

Lemma gz_flush : forall s gh, tr_flush_bits (set_gzhead s gh) = set_gzhead (tr_flush_bits s) gh.
Proof.
  intros s gh. unfold tr_flush_bits, bi_flush. cbn [ds_bi_valid set_gzhead].
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

(* ===================================================================== *)
(** ** _tr_flush_bits(s) as an evt (TrFlushBits6p's E1 contract, as ZdBrP.tr_init_evt) *)

(** the registers _tr_flush_bits keeps: all but a0 .. a5 (stated as U's: all but a0 .. a6) *)
Lemma keep_fb_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                           y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  (forall r : reg, SymEx2Tac.reg_in r TreesApi6p.FB_CLOB = false ->
     OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) r
     = OP.getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) r) ->
  y1 = x1 /\ y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y5 = x5 /\ y6 = x6 /\ y7 = x7 /\ y8 = x8 /\ y9 = x9
  /\ y17 = x17 /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21 /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26
  /\ y27 = x27 /\ y28 = x28 /\ y29 = x29 /\ y30 = x30 /\ y31 = x31.
Proof.
  intros. repeat split;
  [ exact (H (Z_to_bv 5 1) eq_refl) | exact (H (Z_to_bv 5 2) eq_refl) | exact (H (Z_to_bv 5 3) eq_refl)
  | exact (H (Z_to_bv 5 4) eq_refl) | exact (H (Z_to_bv 5 5) eq_refl) | exact (H (Z_to_bv 5 6) eq_refl)
  | exact (H (Z_to_bv 5 7) eq_refl) | exact (H (Z_to_bv 5 8) eq_refl) | exact (H (Z_to_bv 5 9) eq_refl)
  | exact (H (Z_to_bv 5 17) eq_refl)
  | exact (H (Z_to_bv 5 18) eq_refl) | exact (H (Z_to_bv 5 19) eq_refl) | exact (H (Z_to_bv 5 20) eq_refl)
  | exact (H (Z_to_bv 5 21) eq_refl) | exact (H (Z_to_bv 5 22) eq_refl) | exact (H (Z_to_bv 5 23) eq_refl)
  | exact (H (Z_to_bv 5 24) eq_refl) | exact (H (Z_to_bv 5 25) eq_refl) | exact (H (Z_to_bv 5 26) eq_refl)
  | exact (H (Z_to_bv 5 27) eq_refl) | exact (H (Z_to_bv 5 28) eq_refl) | exact (H (Z_to_bv 5 29) eq_refl)
  | exact (H (Z_to_bv 5 30) eq_refl) | exact (H (Z_to_bv 5 31) eq_refl) ].
Qed.

Lemma tr_flush_bits_evt : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) S p ds PBL
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  arr_len (ds_pending_buf ds) = PBL ->
  DS6p.ds6p_scalars m S p ds -> DS6p.ds6p_arrays m S ds -> tree_lens ds -> DS6p.ds6p_pendA m p ds ->
  wr_at psegs m S 5968 -> wr_at psegs m (DSLayout.p_pending_buf p) PBL ->
  ((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + 5968 <= 2^47 -> S mod 8 = 0 ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + PBL <= AddrP.img_lo)
   \/ AddrP.img_hi <= DSLayout.p_pending_buf p) -> DSLayout.p_pending_buf p + PBL <= 2^47 ->
  (S + 5968 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + PBL <= S) ->
  0 < DSLayout.p_window p -> 0 < DSLayout.p_strm p -> DSLayout.p_strm p mod 8 = 0 ->
  0 <= ds_bi_valid ds <= 16 -> 0 <= ds_bi_buf ds < 2^16 -> 0 <= ds_pending ds <= PBL -> ds_pending (tr_flush_bits ds) <= PBL ->
  mem_inv psegs m -> OH.ret_ok x1 -> x10 = Z_to_bv 64 S ->
  evt psegs (fun ms' => exists (y10 y11 y12 y13 y14 y15 y16 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F x1 fc None m' (seg_rom psegs)
      /\ munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + PBL)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m' /\ OS.mem_grows m m'
      /\ DS6p.ds6p_scalars m' S p (tr_flush_bits ds) /\ DS6p.ds6p_arrays m' S (tr_flush_bits ds) /\ tree_lens (tr_flush_bits ds)
      /\ DS6p.ds6p_pendA m' p (tr_flush_bits ds) /\ arr_len (ds_pending_buf (tr_flush_bits ds)) = PBL)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f__tr_flush_bits) fc None m (seg_rom psegs)).
Proof.
  intros F fc m S p ds PBL x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    EL SC AR TL PB WS WB IS SH S8 IP PH DJ PW PS PS8 BVR BBR PEN PROOM MI RET E10.
  subst x10 PBL.
  set (R0 := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  assert (HB : BitsLib.BRH (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) S p (arr_len (ds_pending_buf ds)))
    by (apply brh_of; unfold DSLayout.dsl_SIZE; lia).
  pose proof (br_of_du m S p ds SC AR TL PB ltac:(exact WS) WB IS IP) as BR0.
  assert (BI : SendModel.BINV (arr_len (ds_pending_buf ds)) ds) by (unfold SendModel.BINV; lia).
  destruct (@TrFlushBits6p.tr_flush_bits_run6p_ok (OP.mkFP F fc) _ m m S p _ ds x1 R0 HB RET BR0 BI PROOM eq_refl eq_refl)
    as (R' & m' & RUN & BR' & KEEP).
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. subst R0. apply keep_fb_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  destruct (du_of_br m m' S p ds (tr_flush_bits ds) BR' IS IP MI) as (MU & G & WM & MI' & SC' & AR' & TL' & PB' & LEN').
  exists y10, y11, y12, y13, y14, y15, y16, m'.
  split; [reflexivity|]. unfold DS6p.ds6p_SIZE in MU.
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(* ===================================================================== *)
(** ** one trip, + 0xec .. + 0xdc: dp_iter, the two stores as DS6p fields, _tr_flush_bits, srep_at at dp_step *)

(** a disjunction kept out of lia's sight; [dlia] opens them after a [clear -] *)
Definition dp_hide (P : Prop) : Prop := P.
(* r14: the outside-image facts keep r9's positivity, made explicit before they are hidden *)
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ dp_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (dp_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold dp_hide in *; lia.

Lemma rw_C2_cell : forall (m : mem) a v, rw_cells psegs m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegs m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegs m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite BridgeKit.rdn_conv. rewrite R. cbn [skipn]. rewrite firstn_all2 by (rewrite length_le2; lia).
  rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

Lemma cell_rw_C2s : forall (m : mem) a v A n, MemRel.cell psegs m a 2 v -> wr_at psegs m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegs m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

Lemma dp_trip : forall (Q : machine_state -> Prop) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv : Z) (z : zstrm) (X : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh bits value : Z),
  srep_at m L HA pv z X S p gh -> mem_inv psegs m -> 0 <= bits <= 16 -> -2^31 <= value < 2^31 ->
  ds_pending_out X + ds_pending X + 2 <= ds_pending_buf_size X ->
  (forall (m' : mem) (y10 y11 y12 y13 y14 y15 y16 : word),
     mem_inv psegs m' ->
     munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf X))] m m' ->
     wmono psegs m m' ->
     srep_at m' L HA pv z (dp_step X bits value) S p gh ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x120))) sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits)
                y10 y11 y12 y13 y14 y15 y16 a7
                (Z_to_bv 64 S) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) (Z_to_bv 64 (dp_put X bits)) s7
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x120))) fc None m' (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 value) (Z_to_bv 64 bits) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 S) (Z_to_bv 64 (S + 5936)) (Z_to_bv 64 16) (Z_to_bv 64 (-1)) s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros until value. intros SAt MI BR VR ROOM K.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
  pose proof RG as (_ & PEN0 & _).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *. hide_disj.
  destruct (dp_put_range X bits ltac:(lia) ltac:(lia)) as (PR1 & PR2). unfold Buf_size in PR1.
  (* bi_buf / bi_valid as the walk's cells *)
  pose proof (DSLayout.dsl_bi_buf DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ _ _ _ SC)
    as CBB.
  pose proof (DSLayout.dsl_bi_valid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ _ _ _ SC)
    as CBV.
  cbn [ds_bi_buf ds_bi_valid set_gzhead] in CBB, CBV. unfold DPImg.psegs in CBB, CBV.
  apply cell_rw_C2s with (A := S) (n := 5968) in CBB; [|exact WS1|lia|lia|lia].
  apply cell_rw_C4 with (S := S) in CBV; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
  eapply (dp_iter _ m F fc ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            S bits value (ds_bi_valid X) (ds_bi_buf X) (dp_put X bits) MI BR VR S0 SH ltac:(lia) ltac:(lia) eq_refl CBB CBV).
  intros m1 a1' a2' MI1 MU1 WM1 CBB1 CBV1.
  apply rw_C2_cell in CBB1. apply rw_C4_cell in CBV1.
  (* the scalars of dp_mid at m1: two fields stored, the rest untouched *)
  assert (SCM : DS6p.ds6p_scalars m1 S p (set_gzhead (dp_mid X bits value) gh)).
  { clear - SC MU1 CBB1 CBV1 S0 SH.
    (*                dp_iter's write set leaves the struct's gaps [0,5936) [5938,5940) [5944,5968) *)
    assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
    gapd MU1 S 0 5936 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU1 S 5938 5940 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU1 S 5944 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    eapply fields_upd_all_p; [exact SC |].
    cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
    all: first [ exact I | intros C;
           first [ gap_cell MU1 SG0 SGH C
                 | eapply cell_mod; [eassumption | reflexivity] ] ]. }
  pose proof (ds6u_arrays_munch _ m m1 S X AR MU1 ltac:(cbn [disjoint_from]; clear; repeat split; lia) ltac:(lia) ltac:(lia))
    as AR1.
  pose proof (arr_munch _ m m1 _ 1 1%nat _ _ PB MU1
                ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - A_sb; repeat split; dlia)
                ltac:(lia) ltac:(right; lia) eq_refl) as PB1.
  pose proof (wr_at_transport psegs m m1 _ _ WS1 WM1) as WS2.
  pose proof (wr_at_transport psegs m m1 _ _ WB1 WM1) as WB2.
  (* the mid state's bit buffer, and the flush's room *)
  assert (BVM : 0 <= ds_bi_valid (dp_mid X bits value) <= 16) by (cbn [ds_bi_valid dp_mid set_bi_valid]; lia).
  assert (BBM : 0 <= ds_bi_buf (dp_mid X bits value) < 2^16).
  { cbn [ds_bi_buf dp_mid set_bi_valid set_bi_buf]. apply lor16; [lia|].
    unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  pose proof (flush_inv (dp_mid X bits value) BVM BBM) as FI. cbv zeta in FI.
  destruct FI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & FPN & _).
  cbn [ds_pending dp_mid set_bi_valid set_bi_buf] in FPN.
  (* _tr_flush_bits *)
  eapply evt_cut.
  { eapply (tr_flush_bits_evt F fc m1 S p (set_gzhead (dp_mid X bits value) gh) (arr_len (ds_pending_buf X)));
      [ reflexivity | exact SCM | exact AR1 | exact TL | exact PB1 | exact WS2 | exact WB2 | clear - IS; dlia | lia | exact S8
      | clear - IB; dlia | lia
      | clear - A_sb; dlia | lia | rewrite PSTRM; lia | rewrite PSTRM; exact PV8 | exact BVM | exact BBM
      | cbn [ds_pending set_gzhead dp_mid set_bi_valid set_bi_buf]; lia
      | rewrite gz_flush; cbn [ds_pending set_gzhead]; lia | exact MI1
      | apply OH.ret_ok_even; rewrite unsigned_lit by lia; reflexivity | reflexivity ]. }
  intros ms2 (y10 & y11 & y12 & y13 & y14 & y15 & y16 & m2 & E2 & MU2 & WM2 & MI2 & G2 & SC2 & AR2 & TL2 & PB2 & LEN2).
  subst ms2.
  rewrite gz_flush in SC2, AR2, TL2, PB2, LEN2. fold (dp_step X bits value) in SC2, AR2, TL2, PB2, LEN2.
  (* m -> m2 in one write set *)
  assert (MUA : munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf X))] m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. destruct Hx as (H1 & _). lia.
    - exact MU2. }
  pose proof (wmono_trans psegs m m1 m2 WM1 WM2) as WMA.
  destruct (dp_step_inv X S p bits value RG DZ DB8 DIv BR ROOM)
    as (RG' & DZ' & DB' & DI' & EG & EW & EP & EH & EB & ES & EWB & EPB & EHB & EBB & _).
  apply (K m2 y10 y11 y12 y13 y14 y15 y16 MI2 MUA WMA).
  eapply (srep_at_upd m m2 L HA pv z z X (dp_step X bits value) S p gh _ SAt0 MUA WMA).
  - cbn [disjoint_from]. clear - A_sw A_wb. repeat split; dlia.
  - cbn [disjoint_from]. clear - A_sp A_pb. repeat split; dlia.
  - cbn [disjoint_from]. clear - A_sh A_hb. repeat split; dlia.
  - eapply zsrep_munch; [exact ZS0 | exact MUA | exact WMA |]. cbn [disjoint_from]. clear - A_zs A_zb. repeat split; dlia.
  - exact SC2.
  - exact AR2.
  - exact PB2.
  - exact EG.
  - exact EW.
  - exact EP.
  - exact EH.
  - exact EB.
  - exact ES.
  - exact EWB.
  - exact EPB.
  - exact EHB.
  - exact EBB.
  - exact TL2.
  - exact RG'.
  - exact DZ'.
  - exact DB'.
  - exact DI'.
Qed.

(* ===================================================================== *)
(** ** the model's outcomes *)

Lemma dpm_bad : forall ds bits value, deflateStateCheck ds = true -> deflatePrime_m ds bits value = (ds, Z_STREAM_ERROR).
Proof. intros ds bits value C. unfold deflatePrime_m. rewrite C. reflexivity. Qed.

Lemma dpm_bits : forall ds bits value, deflateStateCheck ds = false -> (bits < 0 \/ 16 < bits) ->
  deflatePrime_m ds bits value = (ds, Z_BUF_ERROR).
Proof.
  intros ds bits value C B. unfold deflatePrime_m. rewrite C. cbv beta iota.
  replace ((bits <? 0) || (16 <? bits))%bool with true; [reflexivity|].
  destruct B as [B|B]; [rewrite (proj2 (Z.ltb_lt _ _) B) | rewrite (proj2 (Z.ltb_lt _ _) B), orb_true_r]; reflexivity.
Qed.

Lemma dpm_room : forall ds bits value, deflateStateCheck ds = false -> 0 <= bits <= 16 ->
  ds_lit_bufsize ds < ds_pending_out ds + 2 -> deflatePrime_m ds bits value = (ds, Z_BUF_ERROR).
Proof.
  intros ds bits value C B R. unfold deflatePrime_m. rewrite C. cbv beta iota.
  rewrite (proj2 (Z.ltb_ge bits 0) ltac:(lia)), (proj2 (Z.ltb_ge 16 bits) ltac:(lia)).
  change (Z.shiftr (Buf_size + 7) 3) with 2. rewrite (proj2 (Z.ltb_lt _ _) R). reflexivity.
Qed.

Lemma dpm_ok : forall ds bits value, deflateStateCheck ds = false -> 0 <= bits <= 16 ->
  ds_pending_out ds + 2 <= ds_lit_bufsize ds -> deflatePrime_m ds bits value = (deflatePrime_loop 20 ds bits value, Z_OK).
Proof.
  intros ds bits value C B R. unfold deflatePrime_m. rewrite C. cbv beta iota.
  rewrite (proj2 (Z.ltb_ge bits 0) ltac:(lia)), (proj2 (Z.ltb_ge 16 bits) ltac:(lia)).
  change (Z.shiftr (Buf_size + 7) 3) with 2. rewrite (proj2 (Z.ltb_ge _ _) R). reflexivity.
Qed.

(** zlib 1.4: Api14.deflatePrime14_m's outcomes. With no pending bytes the move to the buffer's start only resets
    pending_out (an empty slice written back; the two eta steps by [destruct]) *)
Lemma pts0 : forall ds, ds_pending ds = 0 -> pend_to_start ds = set_pending_out ds 0.
Proof.
  intros ds P. unfold pend_to_start. rewrite P.
  destruct (Z.eqb_spec (ds_pending_out ds) 0) as [E|E]; cbn [negb].
  - rewrite <- E. destruct ds; reflexivity.
  - destruct ds; reflexivity.
Qed.

Lemma dpm14_bad : forall ds bits value, deflateStateCheck ds = true -> deflatePrime14_m ds bits value = (ds, Z_STREAM_ERROR).
Proof. intros ds bits value C. unfold deflatePrime14_m. rewrite C. reflexivity. Qed.

Lemma dpm14_bits : forall ds bits value, deflateStateCheck ds = false -> (bits < 0 \/ 16 < bits) ->
  deflatePrime14_m ds bits value = (ds, Z_BUF_ERROR).
Proof.
  intros ds bits value C B. unfold deflatePrime14_m. rewrite C. cbv beta iota.
  replace ((bits <? 0) || (16 <? bits))%bool with true; [reflexivity|].
  destruct B as [B|B]; [rewrite (proj2 (Z.ltb_lt _ _) B) | rewrite (proj2 (Z.ltb_lt _ _) B), orb_true_r]; reflexivity.
Qed.

Lemma dpm14_ok : forall ds bits value, deflateStateCheck ds = false -> 0 <= bits <= 16 -> ds_pending ds = 0 ->
  Z.shiftr (ds_bi_valid ds + bits) 3 <= ds_pending_buf_size ds ->
  deflatePrime14_m ds bits value = (deflatePrime_loop 20 (set_pending_out ds 0) bits value, Z_OK).
Proof.
  intros ds bits value C B P R. unfold deflatePrime14_m. rewrite C. cbv beta iota.
  rewrite (proj2 (Z.ltb_ge bits 0) ltac:(lia)), (proj2 (Z.ltb_ge 16 bits) ltac:(lia)).
  cbn [orb]. rewrite (pts0 ds P). cbv zeta.
  cbn [ds_pending_buf_size ds_pending ds_bi_valid set_pending_out]. rewrite P.
  assert (R' : Z.shiftr (ds_bi_valid ds + bits) 3 <= ds_pending_buf_size ds - 0) by lia.
  rewrite (proj2 (Z.ltb_ge _ _) R'). reflexivity.
Qed.

(** a first trip that leaves bits filled bi_buf, which the flush emptied: the second trip takes the rest *)
Lemma dp_second : forall X bits value, 0 <= ds_bi_valid X <= 16 -> 0 <= bits <= 16 -> bits - dp_put X bits <> 0 ->
  ds_bi_valid X + dp_put X bits = 16
  /\ (ds_bi_valid (dp_step X bits value) = 0 ->
      0 < bits - dp_put X bits <= 16 /\ (bits - dp_put X bits) - dp_put (dp_step X bits value) (bits - dp_put X bits) = 0).
Proof.
  intros X bits value BV BR NZ.
  assert (PE : dp_put X bits = 16 - ds_bi_valid X /\ 16 - ds_bi_valid X <= bits).
  { revert NZ. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid X)); lia. }
  destruct PE as (PE & PL). rewrite PE in *. split; [lia|]. intros E.
  unfold dp_put. rewrite E. unfold Buf_size.
  destruct (Z.ltb_spec (bits - (16 - ds_bi_valid X)) (16 - 0)); lia.
Qed.

Lemma shiftr_int : forall v k, -2^31 <= v < 2^31 -> 0 <= k -> -2^31 <= Z.shiftr v k < 2^31.
Proof.
  intros v k Hv Hk. rewrite Z.shiftr_div_pow2 by lia.
  assert (D : 1 <= 2^k) by (apply (Z.pow_le_mono_r 2 0 k); lia).
  set (d := 2^k) in *. Z.div_mod_to_equations. nia.
Qed.

(* ===================================================================== *)
(** ** deflatePrime_stmtP *)

Theorem deflatePrime_stmtP0_ok : ZdStmt2DP.deflatePrime_stmtP srep_def0.
Proof.
  unfold ZdStmt2DP.deflatePrime_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.P_DEFLATEPRIME.
  intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv bits value z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA BR VR PEN _.   (* r17: the status *)
  unfold ZdStmtDP.ZD_STACK_P in LOSP.
  destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
  pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                     & IB & BU & HWR).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof RG as (STR & PEN0 & _).
  pose proof (proj1 ST) as LO0.
  pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
  destruct (strm_ivls_explicit L pv ds S p BLK)
    as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
  assert (EBI : ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) =
                [(blk_addr bs, blk_addr bs + blk_size bs); (blk_addr bw, blk_addr bw + blk_size bw);
                 (blk_addr bp, blk_addr bp + blk_size bp); (blk_addr bh, blk_addr bh + blk_size bh);
                 (blk_addr bb, blk_addr bb + blk_size bb)]) by (unfold ZdStmt2DP.strm_ivls in ER; congruence).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
  pose proof (DS6p.ds6p_strm _ _ _ _ SC) as CSTRM. pose proof (DS6p.ds6p_status _ _ _ _ SC) as CST.
  unfold DPImg.psegs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
  apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
  assert (ZAN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
  assert (ZFN : bv_unsigned (Z_to_bv 64 AddrP.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
  pose proof (dsk_apart_all pv S p ds APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  unfold DS6p.ds6p_SIZE in *. hide_disj.
  (* a rejection: the frame was the only write *)
  assert (REJ : forall m' : mem, munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m' -> wmono psegs m m' ->
            srep_def0 m' L HA pv z ds /\ munch (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m').
  { intros m' MU' WM'. split.
    - exists S, p, gh. eapply srep_at_munch_off; [exact SAt0 | exact MU' | exact WM' | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia.
    - eapply munch_weaken; [|exact MU']. rewrite EBI. intros x Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I]. }
  assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
  destruct CHKd as [CHK|CHK].
  - (* a rejected state: Z_STREAM_ERROR *)
    rewrite (dpm14_bad ds bits value CHK). cbv beta iota.
    assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
    eapply evt_mono.
    { eapply (dp_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv S (ds_status ds) bits value _ _ MI ST ltac:(lia) PV0 PVH PV8 S0 SH S8
                ltac:(clear - PVS; dlia) ltac:(clear - SS; dlia) (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST NOK STR). }
    intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST').
    destruct (REJ m' MU' WM') as (SR' & MUW).
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc, m'.
    split; [exact E|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [exact MUW|]. split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|]. exact SR'.
  - pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
    specialize (PEN CHK).
    eapply (dp_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv S (ds_status ds) bits value _ _ MI ST ltac:(lia) PV0 PVH PV8 S0 SH S8
              ltac:(clear - PVS; dlia) ltac:(clear - SS; dlia) (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST) CSTRM CST SOK).
    intros m0 a2' a3' MI0 ST0 FR0 MU0 WM0.
    assert (SAt1 : srep_at m0 L HA pv z ds S p gh).
    { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    (* a later rejection: the frame both ways *)
    assert (REJ2 : forall (m' : mem), munch [(bv_unsigned sp + -64, bv_unsigned sp)] m0 m' -> wmono psegs m0 m' ->
              srep_def0 m' L HA pv z ds /\ munch (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds) ++ [(lo, bv_unsigned sp)]) m m'
              /\ wmono psegs m m').
    { intros m' MU' WM'. pose proof (munch_trans _ m m0 m' MU0 MU') as MUA. pose proof (wmono_trans psegs m m0 m' WM0 WM') as WMA.
      destruct (REJ m' MUA WMA) as (SR' & MUW). auto. }
    destruct (Z_lt_le_dec bits 0) as [BN|BN0]; [|destruct (Z_lt_le_dec 16 bits) as [BH|BH]].
    + rewrite (dpm14_bits ds bits value CHK (or_introl BN)). cbv beta iota.
      eapply evt_mono.
      { exact (dp_bits_bad m0 F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (ds_status ds)) a2' a3' a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo S bits value MI0 ST0 ltac:(lia) FR0 BR (or_introl BN)). }
      intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST').
      destruct (REJ2 m' MU' WM') as (SR' & MUW & WMA).
      unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc, m'.
      split; [exact E|]. split; [exact FRM|]. split; [unfold Z_BUF_ERROR; lia|].
      split; [exact MUW|]. split; [exact WMA|]. split; [exact MI'|]. split; [exact ST'|]. exact SR'.
    + rewrite (dpm14_bits ds bits value CHK (or_intror BH)). cbv beta iota.
      eapply evt_mono.
      { exact (dp_bits_bad m0 F fc ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (ds_status ds)) a2' a3' a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo S bits value MI0 ST0 ltac:(lia) FR0 BR (or_intror BH)). }
      intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & ST').
      destruct (REJ2 m' MU' WM') as (SR' & MUW & WMA).
      unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc, m'.
      split; [exact E|]. split; [exact FRM|]. split; [unfold Z_BUF_ERROR; lia|].
      split; [exact MUW|]. split; [exact WMA|]. split; [exact MI'|]. split; [exact ST'|]. exact SR'.
    + (* bits in [0, 16]. zlib 1.4: pending = 0, so the pending move only resets pending_out and the room test passes *)
      pose proof SAt1 as (_ & _ & _ & _ & _ & _ & SC1 & AR1 & _ & _ & _ & _ & _ & _ & _ & PB1 & _ & WR1 & _ & _).
      pose proof (proj1 WR1) as WSm0.
      assert (LB1 : 1 <= ds_lit_bufsize ds) by (rewrite ELB; apply (Z.pow_le_mono_r 2 0); lia).
      assert (LBH : ds_lit_bufsize ds <= 2^15) by (rewrite ELB; apply Z.pow_le_mono_r; lia).
      pose proof (ZdPrimeRawU.dp_shr3_range (ds_bi_valid ds + bits) ltac:(lia)) as SR3.
      rewrite (dpm14_ok ds bits value CHK ltac:(lia) PEN ltac:(lia)). cbv beta iota.
      pose proof (DSLayout.dsl_pending_buf DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                    _ _ _ _ SC1) as CPB.
      pose proof (DSLayout.dsl_pending_out DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                    _ _ _ _ SC1) as CPO.
      pose proof (DSLayout.dsl_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                    _ _ _ _ SC1) as CPN.
      cbn [ds_pending_out ds_pending set_gzhead] in CPO, CPN. unfold DPImg.psegs in CPB, CPO, CPN.
      rewrite PEN in CPN.
      apply CellBridge.cell_ro_cells_C8 in CPB; [|lia|lia]. apply CellBridge.cell_ro_cells_C8 in CPN; [|lia|lia].
      apply cell_rw_C8 with (S := S) in CPO; [|exact WSm0|lia|unfold DS6p.ds6p_SIZE; lia|lia].
      (* + 0x7c .. + 0xcc: pending_out := pending_buf *)
      eapply (dp_pend0 _ m0 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (ds_status ds)) a2' a3'
                a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S bits value
                (DSLayout.p_pending_buf p) (DSLayout.p_pending_buf p + ds_pending_out ds)
                MI0 ltac:(lia) S0 SH ltac:(lia) ltac:(lia) CPB CPO CPN).
      intros m1 a1x a2x a3x MI1 MU1 WM1 CPO1.
      apply rw_C8_cell in CPO1.
      (* srep_at at the state after the move *)
      assert (SAtX : srep_at m1 L HA pv z (set_pending_out ds 0) S p gh).
      { eapply (srep_at_upd m0 m1 L HA pv z z ds (set_pending_out ds 0) S p gh _ SAt1 MU1 WM1).
        - cbn [disjoint_from]. clear - A_sw S0 SH. repeat split; dlia.
        - cbn [disjoint_from]. clear - A_sp S0 SH. repeat split; dlia.
        - cbn [disjoint_from]. clear - A_sh S0 SH. repeat split; dlia.
        - eapply zsrep_munch; [exact (proj1 SAt1) | exact MU1 | exact WM1 |]. cbn [disjoint_from]. clear - A_zs S0 SH.
          repeat split; dlia.
        - clear - SC1 MU1 CPO1 S0 SH.
          (*                dp_pend0's write set leaves the struct's gaps [0,32) [40,5968) *)
          assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
          gapd MU1 S 0 32 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          gapd MU1 S 40 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
          eapply fields_upd_all_p; [exact SC1 |].
          cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
          all: first [ exact I | intros C;
                 first [ gap_cell MU1 SG0 SGH C
                       | eapply cell_mod; [exact CPO1 | rewrite ?Z.add_0_r; reflexivity] ] ].
        - exact (ds6u_arrays_munch _ m0 m1 S ds AR1 MU1 ltac:(cbn [disjoint_from]; clear; repeat split; lia) ltac:(lia) ltac:(lia)).
        - exact (arr_munch _ m0 m1 _ 1 1%nat _ _ PB1 MU1
                   ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - A_sb S0 SH; repeat split; dlia)
                   ltac:(lia) ltac:(right; lia) eq_refl).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - exact TL.
        - exact RG.
        - exact DZ.
        - exact DB8.
        - clear DIv SAt0 SAt1. unfold dsk_inv.
          cbn [ds_wrap ds_level ds_bi_valid ds_bi_buf ds_pending_out ds_pending ds_pending_buf_size ds_strstart ds_lookahead
               ds_window_size ds_window ds_prev ds_head ds_pending_buf ds_high_water ds_insert set_pending_out].
          repeat match goal with |- _ /\ _ => split end;
            first [assumption | match goal with H : _ /\ dp_hide ?D |- ?D => exact (proj2 H) end | lia]. }
      (* the frame and the stack across the store *)
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(unfold dp_frame; cbn [disjoint_from]; simpl_sizes; clear - SS S0 SH LOSP; repeat split; dlia)) as FR1x.
      assert (ST1x : stk psegs m1 lo (bv_unsigned sp + -64))
        by (eapply stk_transport_disjoint; [exact ST0 | exact MU1 | exact WM1
                                           | cbn [disjoint_from]; clear - SS S0 SH LOSP LO0; repeat split; dlia]).
      (* + 0xcc .. + 0x130: the room test, at the moved state's cells *)
      pose proof SAtX as (_ & _ & _ & _ & _ & _ & SCx & _ & _ & RGx & DZx & DBx & _ & _ & _ & _ & _ & _ & _ & DIvx).
      pose proof (DSLayout.dsl_bi_valid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                    _ _ _ _ SCx) as CBVx.
      pose proof (MemRel.fields_nth DPImg.psegs m1 S _ _ 3 24 8%nat _ SCx eq_refl eq_refl) as CPSx.
      pose proof (DSLayout.dsl_pending DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                    _ _ _ _ SCx) as CPNx.
      cbn [ds_bi_valid ds_pending_buf_size ds_pending set_gzhead set_pending_out] in CBVx, CPSx, CPNx.
      unfold DPImg.psegs in CBVx, CPSx, CPNx. rewrite PEN in CPNx.
      apply CellBridge.cell_ro_cells_C4 in CBVx; [|lia|lia]. apply CellBridge.cell_ro_cells_C8 in CPSx; [|lia|lia].
      apply CellBridge.cell_ro_cells_C8 in CPNx; [|lia|lia].
      eapply (dp_args_ok _ m1 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 a1x a2x a3x
                a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 S bits value
                (ds_bi_valid ds) (ds_pending_buf_size ds) 0
                ltac:(lia) S0 SH CBVx ltac:(lia) CPSx CPNx ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
      intros a1w a2w a3w.
      (* the moved state under one name, with what the loop reads of it *)
      assert (ROOMx : ds_pending_out (set_pending_out ds 0) + ds_pending (set_pending_out ds 0) + 4
                      <= ds_pending_buf_size (set_pending_out ds 0))
        by (cbn [ds_pending_out ds_pending ds_pending_buf_size set_pending_out]; lia).
      assert (ELx : arr_len (ds_pending_buf (set_pending_out ds 0)) = arr_len (ds_pending_buf ds)) by reflexivity.
      pose proof DIvx as (_ & _ & BVRx & _).
      remember (set_pending_out ds 0) as X0 eqn:EX0 in *.
      assert (MU01 : munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                       m0 m1).
      { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. destruct Hx as (H1 & _). lia. }
        (* the post from + 0x154, for a final state at a final memory *)
        assert (FIN : forall (mf : mem) (Xf : deflate_state) (b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : word),
           mem_inv psegs mf ->
           munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m0 mf ->
           wmono psegs m0 mf -> stk psegs mf lo (bv_unsigned sp + -64) ->
           rw_cells psegs mf (bv_unsigned sp + -64) (dp_frame ra s0 s1 s2 s3 s4 s5 s6) ->
           srep_at mf L HA pv z Xf S p gh ->
           evt psegs (ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
                        (ZdStmt2DP.blk_ivls L (LibInvD.def_blks ds)) m Z_OK (fun m' => srep_def0 m' L HA pv z Xf))
             (MS (mkR c0 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 c1 c2 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
                      c3 c4 c5 c6 c7 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 (addr! (AddrP.f_deflatePrime + 0x154))) fc None mf (seg_rom psegs))).
        { intros mf Xf b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 MIf MUf WMf STf FRf SAf.
          eapply evt_mono.
          { exact (dp_epi mf F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 b1 b2 b3 b4 b5 b6 b7 s9 s10 s11 t3 t4 t5 t6
                     c0 c1 c2 c3 c4 c5 c6 c7 lo 0 STf ltac:(lia) FRf). }
          intros ms' (E & STf').
          unfold ZdStmt2DP.zd_ret. exists t0, t1, t2, b1, b2, b3, b4, b5, b6, b7, t3, t4, t5, t6, fc, mf.
          split; [exact E|]. split; [exact FRM|]. split; [unfold Z_OK; lia|].
          split.
          { apply (munch_trans _ m m0 mf).
            - eapply munch_weaken; [|exact MU0]. rewrite EBI. intros x Hx. cbn [app outside] in Hx |- *.
              destruct Hx as (_ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
            - eapply munch_weaken; [|exact MUf]. rewrite EBI. intros x Hx. cbn [app outside] in Hx |- *.
              destruct Hx as (H1 & _ & _ & _ & H5 & _ & _). clear - H1 H5 ES ES' EBp EB'. unfold HOOK_HDR in *.
              repeat split; lia. }
          split; [exact (wmono_trans psegs m m0 mf WM0 WMf)|]. split; [exact MIf|]. split; [exact STf'|].
          exists S, p, gh. exact SAf. }
        assert (DFR : disjoint_from [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                        (bv_unsigned sp + -64) 64).
        { cbn [disjoint_from]. clear - SS BS0 LOSP. repeat split; dlia. }
        (* the first trip (zlib 1.4: from the moved state X0 at m1) *)
        eapply (dp_trip _ L HA m1 F fc ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (-5)) a1w a2w a3w
                  a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 pv z X0 S p gh bits value SAtX MI1 ltac:(lia) VR ltac:(lia)).
        intros m2 y10 y11 y12 y13 y14 y15 y16 MI2 MU2 WM2 SAt2.
        rewrite ELx in MU2.
        pose proof (rw_cells_transport psegs _ m1 m2 _ _ FR1x MU2 WM2 ltac:(unfold dp_frame; simpl_sizes; exact DFR)) as FR2.
        assert (ST2 : stk psegs m2 lo (bv_unsigned sp + -64))
          by (eapply stk_transport_disjoint; [exact ST1x | exact MU2 | exact WM2 | cbn [disjoint_from]; clear - SS BS0 LOSP LO0; repeat split; dlia]).
        pose proof (munch_trans _ m0 m1 m2 MU01 MU2) as MU02. pose proof (wmono_trans psegs m0 m1 m2 WM1 WM2) as WM02.
        destruct (dp_put_range X0 bits ltac:(lia) ltac:(lia)) as (PR1 & PR2). unfold Buf_size in PR1.
        destruct (Z.eq_dec (bits - dp_put X0 bits) 0) as [D1|D1].
        -- (* one trip *)
           rewrite (dp_loop_S 19 X0 bits value), (proj2 (Z.eqb_eq _ _) D1). cbv beta iota.
           eapply (dp_back_done _ m2 F fc _ _ gp tp t0 t1 t2 y10 y11 y12 y13 y14 y15 y16 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6
                     S bits value (dp_put X0 bits) ltac:(lia) ltac:(lia) VR D1).
           exact (FIN m2 (dp_step X0 bits value) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI2 MU02 WM02 ST2 FR2 SAt2).
        -- (* two trips: the first filled bi_buf, the flush emptied it, the second takes the rest *)
           rewrite (dp_loop_S 19 X0 bits value), (proj2 (Z.eqb_neq _ _) D1). cbv beta iota.
           destruct (dp_second X0 bits value ltac:(lia) ltac:(lia) D1) as (FULL & SEC).
           destruct (dp_step_inv X0 S p bits value RGx DZx DBx DIvx ltac:(lia) ltac:(lia))
             as (_ & _ & _ & _ & _ & _ & _ & _ & EBL1 & _ & _ & _ & _ & _ & PEN1 & EPO1 & EPS1 & ELB1 & _ & BV1).
           destruct (SEC (BV1 FULL)) as (B1R & D2).
           rewrite (dp_loop_S 18 (dp_step X0 bits value) (bits - dp_put X0 bits) (Z.shiftr value (dp_put X0 bits))),
             (proj2 (Z.eqb_eq _ _) D2). cbv beta iota.
           eapply (dp_back_more _ m2 F fc _ _ gp tp t0 t1 t2 y10 y11 y12 y13 y14 y15 y16 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6
                     S bits value (dp_put X0 bits) ltac:(lia) ltac:(lia) VR D1).
           assert (ROOM2 : ds_pending_out (dp_step X0 bits value) + ds_pending (dp_step X0 bits value) + 2
                           <= ds_pending_buf_size (dp_step X0 bits value)) by lia.
           assert (B1R' : 0 <= bits - dp_put X0 bits <= 16) by lia.
           assert (VR1 : -2^31 <= Z.shiftr value (dp_put X0 bits) < 2^31) by (apply shiftr_int; lia).
           eapply (dp_trip _ L HA m2 F fc _ _ gp tp t0 t1 t2 _ _ _ _ _ _ _ _ _ _ _ s9 s10 s11 t3 t4 t5 t6 pv z
                     (dp_step X0 bits value) S p gh (bits - dp_put X0 bits) (Z.shiftr value (dp_put X0 bits))
                     SAt2 MI2 B1R' VR1 ROOM2).
           intros m3 w10 w11 w12 w13 w14 w15 w16 MI3 MU3 WM3 SAt3.
           rewrite EBL1, ELx in MU3.
           pose proof (rw_cells_transport psegs _ m2 m3 _ _ FR2 MU3 WM3 ltac:(unfold dp_frame; simpl_sizes; exact DFR)) as FR3.
           assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -64))
             by (eapply stk_transport_disjoint; [exact ST2 | exact MU3 | exact WM3 | cbn [disjoint_from]; clear - SS BS0 LOSP LO0; repeat split; dlia]).
           destruct (dp_put_range (dp_step X0 bits value) (bits - dp_put X0 bits) ltac:(rewrite (BV1 FULL); lia) ltac:(lia))
             as (PQ1 & PQ2).
           eapply (dp_back_done _ m3 F fc _ _ gp tp t0 t1 t2 w10 w11 w12 w13 w14 w15 w16 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6
                     S (bits - dp_put X0 bits) (Z.shiftr value (dp_put X0 bits)) (dp_put (dp_step X0 bits value) (bits - dp_put X0 bits))
                     ltac:(lia) ltac:(lia) VR1 D2).
           exact (FIN m3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MI3 (munch_trans _ m0 m2 m3 MU02 MU3) (wmono_trans psegs m0 m2 m3 WM02 WM3)
                    ST3 FR3 SAt3).
Qed.
