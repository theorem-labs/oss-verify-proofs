(*              (Part D A-lib,           ): ZdStmt2DU.deflateResetKeep_stmtU for ZdRepU.srep_def: ZdResetRawU's walk
   (entry, rejected status, the stores and the checksum call, the return), _tr_init through ZdBrU.tr_init_evt, and the
   model (zmodel Deflate.deflateResetKeep), with srep_at moved by ZdUpdU. The checksum calls' contracts are the arms'
   CkStmtDU.ck_libDU, a section hypothesis here as in the arms. *)
(* r11 (E2a,           ): the theorems here are for ZdRepU.srep_def0, r10's exact form (renamed ..._stmtU0_...);
   ZdLiftU carries each to r11's twin srep_def. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
(* zlib 1.4 (                 ): the model row is Api14.deflateResetKeep14_m (gzhead := 0; matches kept at level 0,
   zero otherwise; after _tr_init block_start := strstart, lookahead := 0, match_length := prev_length := 2,
   match_available := 0). ZdResetRawU's 1.4 walk names those stores; this text follows it. STATEMENT CHANGES here:
   drk_ok / drk_bad / rk_fin / rk_fin_inv and deflateResetKeep_gen speak of the 1.4 row and its end state [rk_end]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require CkStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdBrU ZdResetRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the model: deflateResetKeep_m on the driver's z_stream, before and after _tr_init *)

(** the z_stream scalars after the reset (zmodel: total_in / total_out 0, msg NULL, data_type Z_UNKNOWN), adler set *)
Definition rk_cs (z : zstrm) (adl : Z) : cstrm :=
  cset_adler (cset_data_type (cset_msg (cset_total_out (cset_total_in (cstrm_of_call (mkZCall [] 0 z)) 0) 0) MSG_NULL) Z_UNKNOWN) adl.

(** the state before _tr_init, in setter form (no test on the wrapper's sign) *)
Definition rk_mid (ds : deflate_state) (z : zstrm) : deflate_state :=
  set_last_flush
    (set_strm
       (set_status
          (set_wrap (set_pending_out (set_pending (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) 0) 0) (rk_wrap (ds_wrap ds)))
          (if rk_wrap (ds_wrap ds) =? 2 then GZIP_STATE else INIT_STATE))
       (rk_cs z (if rk_wrap (ds_wrap ds) =? 2 then crc32_init else adler32_init)))
    (-2).

Lemma set_wrap_same : forall s, set_wrap s (ds_wrap s) = s.
Proof. intros s. destruct s. reflexivity. Qed.

(** the wrapper the model tests, after the strm / pending / pending_out stores *)
Lemma wrap_s2 : forall ds c st, ds_wrap (set_pending_out (set_pending (set_strm (set_strm ds c) st) 0) 0) = ds_wrap ds.
Proof. reflexivity. Qed.

(** zlib 1.4: the matches value the code keeps across _tr_init, and the stores after it *)
Definition rk_mt (ds : deflate_state) : Z := if ds_level ds =? 0 then ds_matches ds else 0.
(* the same lets, in the same order, as Api14.deflateResetKeep14's tail: drk_ok then closes on equal terms (a first
   form of rk_post, nested by hand, made drk_ok's last `reflexivity` run past the per-text cap: build b53x / b54x) *)
Definition rk_post (d : deflate_state) (mt : Z) : deflate_state :=
  let s := set_matches d mt in
  let s := set_block_start s (ds_strstart s mod 2 ^ 32) in
  let s := set_lookahead s 0 in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_prev_length s (MIN_MATCH - 1) in
  set_match_available s 0.
(** the state after the 1.4 reset *)
Definition rk_end (ds : deflate_state) (z : zstrm) : deflate_state :=
  rk_post (tr_init (set_gzhead (rk_mid ds z) 0)) (rk_mt ds).

(** the lines 1.3.1 and 1.4 share (Api14.rk_prefix), in this text's setter form *)
Lemma rk_prefix_mid : forall ds z, rk_prefix (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = rk_mid ds z.
Proof.
  intros ds z. unfold rk_prefix, rk_mid, rk_wrap, rk_cs. cbv zeta. rewrite !wrap_s2.
  destruct (ds_wrap ds <? 0); reflexivity.
Qed.

Lemma drk_ok : forall ds z, deflateStateCheck ds = false ->
  deflateResetKeep14_m ds (mkZCall [] 0 z) = (rk_end ds z, zret_of_cs (ds_strm (rk_end ds z)) Z_OK).
Proof.
  intros ds z CHK. unfold deflateResetKeep14_m, deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false by (rewrite <- CHK; reflexivity).
  rewrite rk_prefix_mid. cbv zeta.
  change (if ds_level (set_gzhead (rk_mid ds z) 0) =? 0 then ds_matches (set_gzhead (rk_mid ds z) 0) else 0)
    with (rk_mt ds).
  unfold rk_end, rk_post. cbv zeta.
  reflexivity.
Qed.

Lemma drk_bad : forall ds z, deflateStateCheck ds = true ->
  deflateResetKeep14_m ds (mkZCall [] 0 z)
  = (set_strm ds (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros ds z CHK. unfold deflateResetKeep14_m, deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with true by (rewrite <- CHK; reflexivity).
  reflexivity.
Qed.

Lemma zs_call : forall z, zstrm_of_cs (cstrm_of_call (mkZCall [] 0 z)) = z.
Proof. intros z. destruct z. reflexivity. Qed.

(** the fields of the state after the reset (each a projection through tr_init with a closed or [ds]-side right side,
    which conversion settles at once) *)
Lemma rk_fin : forall ds z,
  let d := rk_end ds z in
  ds_status d = (if rk_wrap (ds_wrap ds) =? 2 then 57 else 42) /\ ds_pending d = 0 /\ ds_pending_out d = 0
  /\ ds_wrap d = rk_wrap (ds_wrap ds) /\ ds_last_flush d = -2 /\ ds_bi_valid d = 0 /\ ds_bi_buf d = 0
  /\ ds_strstart d = ds_strstart ds /\ ds_lookahead d = 0 /\ ds_high_water d = ds_high_water ds
  /\ ds_w_bits d = ds_w_bits ds /\ ds_hash_bits d = ds_hash_bits ds /\ ds_level d = ds_level ds
  /\ ds_w_size d = ds_w_size ds /\ ds_w_mask d = ds_w_mask ds /\ ds_hash_size d = ds_hash_size ds
  /\ ds_hash_mask d = ds_hash_mask ds /\ ds_hash_shift d = ds_hash_shift ds /\ ds_lit_bufsize d = ds_lit_bufsize ds
  /\ ds_window_size d = ds_window_size ds /\ ds_pending_buf_size d = ds_pending_buf_size ds
  /\ ds_window d = ds_window ds /\ ds_prev d = ds_prev ds /\ ds_head d = ds_head ds /\ ds_pending_buf d = ds_pending_buf ds
  /\ ds_gzhead d = 0 /\ ds_self_blk d = ds_self_blk ds /\ ds_window_blk d = ds_window_blk ds
  /\ ds_prev_blk d = ds_prev_blk ds /\ ds_head_blk d = ds_head_blk ds /\ ds_pending_buf_blk d = ds_pending_buf_blk ds
  /\ ds_strm d = rk_cs z (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1).
Proof. intros ds z. cbv zeta. repeat match goal with |- _ /\ _ => split end; reflexivity. Qed.

Lemma rk_wrap_range : forall w, -2 <= w <= 2 -> 0 <= rk_wrap w <= 2.
Proof. intros w H. unfold rk_wrap. destruct (Z.ltb_spec w 0); lia. Qed.

(** srep_def's model invariants hold after the reset *)
Lemma rk_fin_inv : forall ds z S p,
  dsk_ranges ds -> dsizesU ds -> dsk_bytes ds -> dsk_inv ds S p ->
  let d := rk_end ds z in dsk_ranges d /\ dsizesU d /\ dsk_bytes d /\ dsk_inv d S p.
Proof.
  intros ds z S p RG DZ DB DI. cbv zeta.
  destruct (rk_fin ds z) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17
                             & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & _).
  cbv zeta in *. pose proof DI as (WR & DIr). pose proof (rk_wrap_range _ WR) as RW.
  assert (EIN : ds_insert (rk_end ds z) = ds_insert ds) by reflexivity.   (* r14b *)
  unfold dsk_ranges, dsizesU, dsk_bytes, dsk_inv in *.
  rewrite E1, E2, E3, E4, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25, EIN.
  (* lia in small contexts first: RG, DZ, DB, DI are unfolded conjunctions here (l.140 4.1 s, l.143 10.1 s u in g10) *)
  split; [destruct (rk_wrap (ds_wrap ds) =? 2); first [ (clear - RG RW; lia) | (clear - RG RW DZ DB; lia) | lia ]|].
  split; [exact DZ|]. split; [exact DB|].
  destruct DIr as (LV & BV & BB & PO & POP & rest).
  split; [first [ (clear - RW; lia) | lia ]|]. split; [exact LV|].
  split; [first [ (clear - RW; lia) | lia ]|]. split; [first [ (clear - RW; lia) | lia ]|].
  split; [first [ (clear - RW; lia) | lia ]|].
  (* 0 + 0 <= pending_buf_size: from POP (pending_out + pending <= size) and the two lower bounds (g11: clear - PBS
     failed, PBS being size = 4 * 2^.., and the fallback lia over the whole context took 10.7 s u) *)
  split; [pose proof DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PBS);
          first [ (clear - PO POP RG; lia) | (clear - PBS PO POP RG DZ; lia) | lia ]|].
  destruct rest as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16).
  repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
Qed.

(** the DS6u facts do not read gzhead's id: moved across set_gzhead for an abstract state (no reduction of it) *)
Lemma arrays_gz : forall (m : mem) S X gh, DS6u.ds6u_arrays m S (set_gzhead X gh) -> DS6u.ds6u_arrays m S X.
Proof. intros m S X gh H. exact H. Qed.
Lemma pendA_gz : forall (m : mem) p X gh, DS6u.ds6u_pendA m p (set_gzhead X gh) -> DS6u.ds6u_pendA m p X.
Proof. intros m p X gh H. exact H. Qed.
Lemma tree_lens_gz : forall X gh, tree_lens (set_gzhead X gh) -> tree_lens X.
Proof. intros X gh H. exact H. Qed.

(** zlib 1.4: `lw s2,matches` sign-extends, `sw s2,matches` stores the low word back: the same 4 bytes *)
Lemma swrap32_mod : forall v, bv_swrap 32 (bv_unsigned (Z_to_bv 64 v)) mod 2 ^ 32 = v mod 2 ^ 32.
Proof.
  intros v. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296.
  change (Z.div 4294967296 2) with 2147483648. change (2 ^ 32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** zlib 1.4: the stores after _tr_init against set_gzhead, and the facts that do not read the fields they set *)
Lemma set_gzhead_idem : forall X g g', set_gzhead (set_gzhead X g) g' = set_gzhead X g'.
Proof. intros X g g'. destruct X; reflexivity. Qed.
Lemma rk_post_gz : forall T g mt, rk_post (set_gzhead T g) mt = set_gzhead (rk_post T mt) g.
Proof. intros T g mt. destruct T; reflexivity. Qed.
Lemma rk_end_gz : forall ds z, set_gzhead (rk_end ds z) 0 = set_gzhead (rk_post (tr_init (rk_mid ds z)) (rk_mt ds)) 0.
Proof. intros ds z. unfold rk_end. rewrite tr_init_gzhead, rk_post_gz, set_gzhead_idem. reflexivity. Qed.
Lemma arrays_post : forall (m : mem) S X mt, DS6u.ds6u_arrays m S X -> DS6u.ds6u_arrays m S (rk_post X mt).
Proof. intros m S X mt H. exact H. Qed.
Lemma pendA_post : forall (m : mem) p X mt, DS6u.ds6u_pendA m p X -> DS6u.ds6u_pendA m p (rk_post X mt).
Proof. intros m p X mt H. exact H. Qed.
Lemma tree_lens_post : forall X mt, tree_lens X -> tree_lens (rk_post X mt).
Proof. intros X mt H. exact H. Qed.

(** zlib 1.4: srep_at after a call that also clears gzhead (ZdUpdU.srep_at_upd keeps the header pointer; here the
    struct's gzhead cell holds 0 and the model's header id is 0) *)
Lemma srep_at_upd_gz0 : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep m' pv S z' -> DS6u.ds6u_scalars m' S p (set_gzhead ds' 0) -> DS6u.ds6u_arrays m' S ds' -> DS6u.ds6u_pendA m' p ds' ->
  ds_gzhead ds' = 0 -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z' ds' S p 0.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [unfold gzh_addr; rewrite EG; reflexivity|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(*             speed: one rw_cells hypothesis H across _tr_init's footprint (struct + pending buffer), the disjointness
   lia in a small context given by the caller as SOL (post_call's slia over the whole context: 17 x ~1.1 s = 18.4 s u
   of the call, g12 profile); the engine's own slia stays as fallback *)
Ltac rk_tr H MU WM SOL :=
  lazymatch type of MU with
  | munch ?W ?m ?m' =>
      apply (rw_cells_transport psegs W m m' _ _) in H;
      [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; first [ SOL | slia ] ]
  end.

(* ===================================================================== *)
(** ** deflateResetKeep_stmtU *)

Section Reset.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDU.ck_libDU (OP.mkFP F fc).

  (** the statement with the stack budget the walk really needs (256 bytes below sp), so deflateReset can call it
      from inside its own frame *)
  Lemma deflateResetKeep_gen : forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo pv : Z) (z : zstrm) (ds : deflate_state),
    srep_def0 m L HA pv z ds ->
    mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 256 <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> ZdStmt2DU.stk_apart L pv ds lo sp ->
    evt psegs
      (fun ms' => let '(ds', zr) := deflateResetKeep14_m ds (mkZCall [] 0 z) in
         ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DU.strm_ivls L pv ds) m (zr_rc zr)
           (fun m' => srep_def0 m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_deflateResetKeep) fc None m (seg_rom psegs)).
  Proof.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds SR MI ST LOSP SP16 RA2 FRM SA.
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & ZAL & ZFR & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST) as LO0.
    pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds S p BLK) as (bs & bw & bp & bh & bb & ER & ES & ES' & _ & _ & _ & _ & _ & _ & EBp & EB').
    pose proof (dsk_apart_all pv S p ds APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & HWR).
    unfold DS6u.ds6u_SIZE in *.
    pose proof (DS6u.ds6u_strm _ _ _ _ SC) as CSTRM. pose proof (DS6u.ds6u_status _ _ _ _ SC) as CST.
    unfold Segs6u.s6u_segs in CSTRM, CST. rewrite PSTRM in CSTRM. cbn [ds_status set_gzhead] in CST.
    apply CellBridge.cell_ro_cells_C8 in CSTRM; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CST; [|lia|lia].
    pose proof RG as RG0. unfold dsk_ranges in RG.
    assert (ZAN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zalloc_hook) <> 0) by (vm_compute; discriminate).
    assert (ZFN : bv_unsigned (Z_to_bv 64 AddrU.f_fa_zfree_hook) <> 0) by (vm_compute; discriminate).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    (* (a plain `destruct .. eqn:` searches the goal, whose post holds the whole model call: slow) *)
    assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
    destruct CHKd as [CHK|CHK].
    - (* rejected: Z_STREAM_ERROR, only the frame written *)
      rewrite (drk_bad ds z CHK). cbv beta iota.
      assert (NOK : ~ dstatus_ok (ds_status ds)) by (intros H; apply deflateStateCheck_false in H; congruence).
      eapply evt_mono.
      + eapply (rk_bad m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  lo pv S (ds_status ds)).
        all: first [ exact (proj1 ZAL) | exact (proj1 ZFR) | exact (proj1 ZST) | eassumption | lia ].
      + intros ms' (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & ST').
        unfold ZdStmt2DU.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc, m'.
        split; [exact E|]. split; [exact FRM|]. split; [cbn; unfold Z_STREAM_ERROR; lia|].
        split.
        { eapply munch_weaken; [|exact MU]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I]. }
        split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
        cbn [zr_strm zret_of_cs]. rewrite zs_call. exists S, p, gh. apply srep_at_set_strm.
        eapply srep_at_munch_off; [exact SAt0 | exact MU | exact WM | ..].
        all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; lia.
    - (* accepted *)
      pose proof (proj1 (deflateStateCheck_false ds) CHK) as SOK.
      rewrite (drk_ok ds z CHK). cbv beta iota.
      (* the entry, the frame, the state checks: on to + 0x84 *)
      eapply (rk_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv S (ds_status ds) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) (Z_to_bv 64 AddrU.f_fa_zfree_hook)
                MI ST ltac:(lia) PV0 PVH PV8 ltac:(lia) ltac:(lia) S8 PVS SS (proj1 ZAL) ZAN (proj1 ZFR) ZFN (proj1 ZST)
                CSTRM CST SOK).
      intros m0 a2' a3' a4' MI0 ST0 FR0 MU0 WM0.
      (* srep_at at m0 (only the frame changed), and the cells the body reads and writes *)
      assert (SAt1 : srep_at m0 L HA pv z ds S p gh).
      { eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
        all: cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; lia. }
      destruct SAt1 as (ZS1 & _ & _ & _ & _ & _ & SC1 & AR1 & _ & _ & _ & _ & _ & _ & _ & PB1 & _ & WR1 & _ & _).
      unfold zsrep, zsrep_hz in ZS1.
      destruct ZS1 as (ZST1 & ZAL1 & ZFR1 & ZOP1 & ZTI1 & ZTO1 & ZDT1 & ZAD1 & (ma & MA & ZMS1)
                       & (ni & ai & no & ao & rs & CN1 & CA1 & CO1 & CV1 & CR1) & _).
      destruct WR1 as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
      pose proof (DS6u.ds6u_pending_buf _ _ _ _ SC1) as C16. pose proof (DS6u.ds6u_status _ _ _ _ SC1) as C8s.
      pose proof (DS6u.ds6u_pending_out _ _ _ _ SC1) as C32. pose proof (DS6u.ds6u_pending _ _ _ _ SC1) as C40.
      pose proof (DS6u.ds6u_wrap _ _ _ _ SC1) as C48. pose proof (DS6u.ds6u_last_flush _ _ _ _ SC1) as C76.
      unfold Segs6u.s6u_segs in C16, C8s, C32, C40, C48, C76.
      cbn [ds_status ds_pending_out ds_pending ds_wrap ds_last_flush set_gzhead] in C8s, C32, C40, C48, C76.
      apply CellBridge.cell_ro_cells_C8 in C16; [|lia|lia].
      apply cell_rw_C4 with (S := S) in C8s; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C8 with (S := S) in C32; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C8 with (S := S) in C40; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in C48; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in C76; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      (* zlib 1.4: the level and matches cells (read), the gzhead cell (cleared) *)
      pose proof (DS6u.ds6u_level _ _ _ _ SC1) as C196.
      pose proof (MemRel.fields_nth Segs6u.s6u_segs m0 S _ _ 54 5928 4%nat _ SC1 eq_refl eq_refl) as C5928.
      pose proof (MemRel.fields_nth Segs6u.s6u_segs m0 S _ _ 7 56 8%nat _ SC1 eq_refl eq_refl) as C56.
      unfold Segs6u.s6u_segs in C196, C5928, C56.
      cbn [ds_level ds_matches ds_gzhead set_gzhead] in C196, C5928, C56.
      apply CellBridge.cell_ro_cells_C4 in C196; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in C5928; [|lia|lia].
      apply cell_rw_C8 with (S := S) in C56; [|exact WS1|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      (* + 0x70 on, to _tr_init's entry *)
      eapply (rk_body _ m0 F fc ra sp gp tp t0 t1 t2 s1 a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo (bv_unsigned sp + -32) pv S (ds_wrap ds) (ds_level ds) (ds_matches ds) (Z_to_bv 64 (DSLayout.p_pending_buf p))
                _ _ _ _ _ _ _ _ _ _ (CK F fc) MI0 ST0 ltac:(clear - LOSP; lia) ltac:(clear - SPR; lia) PV0 PVH PV8
                ltac:(clear - IS; lia) SH S8 ltac:(clear - PVS; lia) ltac:(clear - SS; lia) A_zs ltac:(clear - WRR; lia)
                ltac:(clear - LVR; lia) C196 C5928 C56
                C16 ZTI1 ZTO1 ZMS1 ZDT1 ZAD1 C8s C32 C40 C48 C76).
      intros m1 t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' MI1 ST1 MU1 WM1 N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 N11.
      (* the scalars of the state before _tr_init, at m1: six fields stored (1.4: gzhead too), the rest untouched *)
      assert (SCY : DS6u.ds6u_scalars m1 S p (set_gzhead (rk_mid ds z) 0)).
      { clear - SC1 MU1 N6 N7 N8 N9 N10 N11 SS A_zs S0 SH LOSP SPR.
        eapply fields_upd; [exact SC1 | reflexivity |].
        intros k o w v v' HL HV HV' C.
        do 20 (destruct k as [|k];
               [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                 first [ eapply cell_munch; [exact C | exact MU1 | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                       | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                       | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ]
               | ]).   (*             speed: do 60 as 3 sentences *)
        do 20 (destruct k as [|k];
               [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                 first [ eapply cell_munch; [exact C | exact MU1 | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                       | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                       | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ]
               | ]).
        do 20 (destruct k as [|k];
               [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                 first [ eapply cell_munch; [exact C | exact MU1 | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                       | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                       | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ]
               | ]).
        destruct k; cbn in HL; discriminate. }
      (* the facts _tr_init and the return need, moved to m1 *)
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS SS LOSP SPR; repeat split; lia)) as FR1.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZST1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZST2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZAL1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZAL2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZFR1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZFR2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ ZOP1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as ZOP2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ CN1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CN2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ CA1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CA2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ CO1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CO2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ CV1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CV2.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ CR1 MU1 WM1
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - PVS A_zs LOSP SPR; repeat split; lia)) as CR2.
      pose proof (ds6u_arrays_munch _ m0 m1 S ds AR1 MU1
                    ltac:(cbn [disjoint_from]; clear - SS A_zs LOSP SPR; repeat split; lia)
                    ltac:(clear - IS; lia) ltac:(clear - SH; lia)) as AR2.
      pose proof (arr_munch _ m0 m1 _ 1 1%nat _ _ PB1 MU1
                    ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - BS0 A_zb A_sb LOSP SPR; repeat split; lia)
                    ltac:(clear - IB; lia) ltac:(right; clear - BU; lia) eq_refl) as PB2.
      pose proof (wr_at_transport psegs m0 m1 _ _ WS1 WM1) as WS2.
      pose proof (wr_at_transport psegs m0 m1 _ _ WB1 WM1) as WB2.
      (* one write set from m: the stack below sp, the z_stream, the struct, the pending buffer *)
      assert (MUA : munch [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                           (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m1).
      { apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx LOSP.
          destruct Hx as (Hl & _). split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx LOSP.
          destruct Hx as (Hl & Hp & Hs & _). repeat split; lia. }
      pose proof (wmono_trans psegs m m0 m1 WM0 WM1) as WMA.
      (* the write set apart from the three arrays the call leaves alone (for srep_at_upd at the end) *)
      assert (DW : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                  (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                     (DSLayout.p_window p) (arr_len (ds_window ds)))
        by (cbn [disjoint_from]; clear - WS0 A_zw A_sw A_wb; repeat split; lia).
      assert (DP : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                  (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                     (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)))
        by (cbn [disjoint_from]; clear - PS0 A_zp A_sp A_pb; repeat split; lia).
      assert (DH : disjoint_from [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                                  (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))]
                     (DSLayout.p_head p) (2 * arr_len (ds_head ds)))
        by (cbn [disjoint_from]; clear - HS0 A_zh A_sh A_hb; repeat split; lia).
      clear MU0 MU1 WM0 WM1 A_zw A_zp A_zh A_sw A_sp A_sh A_wp A_wh A_wb A_ph A_pb A_hb WS0 PS0 HS0 PVS
        ZST1 ZAL1 ZFR1 ZOP1 CN1 CA1 CO1 CV1 CR1 FR0 C16 C8s C32 C40 C48 C76.
      (*             speed: the call's post_call drops N6-N11 (struct cells _tr_init writes: no disjointness proof), each
         after a failing size + lia attempt over this context (g10: the call 39.5 s u); they are used only in SCY *)
      clear N6 N7 N8 N9 N10 N11.
      (* _tr_init *)
      (*             speed (    ): the call and each of its premises as separate sentences (z14: 42.4 s u as one sentence) *)
      (* the call as evt_cut + the post by hand (what post_call does, each transport's lia in a small context) *)
      eapply evt_cut; [eapply (tr_init_evtL F fc m1 S p (set_gzhead (rk_mid ds z) 0) (arr_len (ds_pending_buf ds))) |].
      1: reflexivity. 1: exact SCY. 1: exact AR2. 1: exact TL. 1: exact PB2. 1: exact WS2. 1: exact WB2. 1: exact IS.
      1: exact SU. 1: exact S8. 1: exact IB. 1: exact BU. 1: exact A_sb. 1: (clear - IW; lia).
      1: (rewrite PSTRM; exact PV0). 1: (rewrite PSTRM; exact PV8). 1: exact MI1. 1: reflexivity. 1: reflexivity.
      intros ms' (rq10 & rq11 & rq12 & rq13 & rq14 & rq15 & rq16 & rq17 & m2 & Etr & MUc & WMc & MI2 & MG2 & SCP & ARP
                  & TLP & PBP & PBL2).
      subst ms'.
      rk_tr FR1 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr ZST2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr ZAL2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr ZFR2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr ZOP2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr CN2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr CA2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr CO2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr CV2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr CR2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr N1 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr N2 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr N3 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr N4 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      rk_tr N5 MUc WMc ltac:(clear - A_zs A_zb A_sb SS BS0 PV0 PVH S0 SH LOSP SPR; repeat split; lia).
      lazymatch type of MUc with
      | munch ?Wc _ _ =>
          apply (stk_transport_disjoint psegs Wc m1 m2 _ _) in ST1;
            [ | exact MUc | exact WMc
              | cbn [disjoint_from]; first [ (clear - A_sb SS BS0 S0 SH LOSP SPR; repeat split; lia) | slia ] ]
      end.
      (* the munch from m to m2, as the MUA proof above: `exact MUc` first, then the sub-footprint fact by hand
         (one sentence with tauto / slia on the sub_fp goal: 707 s u in g15, 682 s u in g16) *)
      apply (munch_trans _ m m1 m2) in MUA; [ | eapply munch_weaken; [ | exact MUc ] ].
      2: { intros xq Hxq. cbn [outside] in Hxq |- *.
           destruct Hxq as (_ & _ & Hs & Hb & _). exact (conj Hs (conj Hb I)). }
      apply (wmono_trans psegs m m1 m2) in WMA; [ | exact WMc ].
      apply (wr_at_transport psegs m1 m2 _ _) in WS2; [ | exact WMc ].
      apply (wr_at_transport psegs m1 m2 _ _) in WB2; [ | exact WMc ].
      clear MUc WMc MI1.
      (* the z_stream at m2: the five stored scalars, the rest untouched *)
      assert (ZS2 : zsrep m2 pv S (mkZS 0 0 (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1) Z_UNKNOWN MSG_NULL)).
      { unfold zsrep, zsrep_hz. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
        split; [exact ZST2|]. split; [exact ZAL2|]. split; [exact ZFR2|]. split; [exact ZOP2|].
        split; [exact N1|]. split; [exact N2|]. split; [exact N4|]. split; [exact N5|].
        split; [exists 0; split; [reflexivity | exact N3]|].
        split; [exists ni, ai, no, ao, rs; exact (conj CN2 (conj CA2 (conj CO2 (conj CV2 CR2))))|].
        clear - PV0 PV8 PVH. unfold Z_UNKNOWN. destruct (rk_wrap (ds_wrap ds) =? 2); repeat split; lia. }
      (* zlib 1.4: the cells the stores after _tr_init read and write, at m2 *)
      pose proof (wr_at_transport psegs m m2 _ _ (proj1 WRb) WMA) as WS3.
      pose proof (DS6u.ds6u_strstart _ _ _ _ SCP) as D172.
      pose proof (MemRel.fields_nth Segs6u.s6u_segs m2 S _ _ 54 5928 4%nat _ SCP eq_refl eq_refl) as D5928.
      pose proof (DS6u.ds6u_block_start _ _ _ _ SCP) as D152. pose proof (DS6u.ds6u_match_length _ _ _ _ SCP) as D160.
      pose proof (DS6u.ds6u_match_available _ _ _ _ SCP) as D168. pose proof (DS6u.ds6u_lookahead _ _ _ _ SCP) as D180.
      pose proof (DS6u.ds6u_prev_length _ _ _ _ SCP) as D184.
      unfold Segs6u.s6u_segs in D172, D5928, D152, D160, D168, D180, D184.
      change (ds_strstart (tr_init (set_gzhead (rk_mid ds z) 0))) with (ds_strstart ds) in D172.
      apply CellBridge.cell_ro_cells_C4 in D172; [|lia|lia].
      apply cell_rw_C4 with (S := S) in D5928; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C8 with (S := S) in D152; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in D160; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in D168; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in D180; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      apply cell_rw_C4 with (S := S) in D184; [|exact WS3|lia|unfold DS6u.ds6u_SIZE; lia|lia].
      (* the return: + 0x128, the six stores, the epilogue *)
      eapply evt_mono.
      { eapply (rk_tail m2 F fc ra sp gp tp _ _ _ s0 s1 _ _ _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _
                  lo S (ds_strstart ds) _ _ _ _ _ _ _ MI2 ST1 ltac:(clear - LOSP; lia) ltac:(clear - IS; lia) SH S8 SS
                  ltac:(clear - RG; lia) FR1 D172 D5928 D152 D160 D168 D180 D184). }
      intros ms' (b1' & b2' & m3 & E & MU3 & WM3 & MI3 & ST3 & M1 & M2 & M3 & M4 & M5 & M6).
      assert (MUB : munch [(lo, bv_unsigned sp); (pv, pv + 112); (S, S + 5968);
                           (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m3).
      { apply (munch_trans _ m m2 m3); [exact MUA|].
        eapply munch_weaken; [|exact MU3]. intros xb Hx. cbn [outside] in Hx |- *. clear - Hx.
        destruct Hx as (_ & _ & Hs & _). repeat split; lia. }
      pose proof (wmono_trans psegs m m2 m3 WMA WM3) as WMB.
      unfold ZdStmt2DU.zd_ret. do 16 eexists.
      split; [exact E|]. split; [exact FRM|]. split; [cbn; unfold Z_OK; lia|].
      split.
      { eapply munch_weaken; [|exact MUB]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
        unfold ZdStmtDU.ZSTRM_SIZE in Hx. destruct Hx as (H1 & H2 & _ & _ & _ & H6 & H7 & _).
        clear - H1 H2 H6 H7 ES ES' EBp EB'. unfold HookU.HOOK_HDR, DS6u.ds6u_SIZE in *. repeat split; lia. }
      split; [exact WMB|]. split; [exact MI3|]. split; [exact ST3|].
      (* srep_def at the reset state (1.4: the header id and the gzhead cell are 0) *)
      cbn [zr_strm zret_of_cs]. exists S, p, 0.
      destruct (rk_fin ds z) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17
                                 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F28 & F29 & F30 & F31 & F32).
      destruct (rk_fin_inv ds z S p RG0 DZ DB8 DIv) as (RGd & DZd & DBd & DId).
      (* the z_stream, the arrays and the pending buffer at m3 (the six stores lie in the struct's scalars) *)
      pose proof (zsrep_munch _ m2 m3 pv S _ ZS2 MU3 WM3
                    ltac:(cbn [disjoint_from]; clear - A_zs; repeat split; lia)) as ZS3.
      pose proof (ds6u_arrays_munch _ m2 m3 S _ ARP MU3
                    ltac:(cbn [disjoint_from]; clear; repeat split; lia)
                    ltac:(clear - IS; lia) ltac:(clear - SH; lia)) as AR3.
      assert (PBQ : DS6u.ds6u_pendA m2 p ds) by exact PBP.
      pose proof (arr_munch _ m2 m3 _ 1 1%nat _ _ PBQ MU3
                    ltac:(cbn [disjoint_from]; rewrite Z.mul_1_l; clear - A_sb; repeat split; lia)
                    ltac:(clear - IB; lia) ltac:(right; clear - BU; lia) eq_refl) as PB3.
      (* the scalars at m3: matches, block_start, match_length, match_available, lookahead, prev_length stored *)
      assert (CM : MemRel.cell psegs m3 (S + 5928) 4 (rk_mt ds)).
      { clear - M1. unfold rk_mt. revert M1. destruct (ds_level ds =? 0); intros M1.
        - unfold sx32 in M1. apply rw_C4_cell in M1. eapply cell_mod; [exact M1 | apply swrap32_mod].
        - apply rw_C4_cell in M1. exact M1. }
      assert (CB : MemRel.cell psegs m3 (S + 152) 8 (ds_strstart ds mod 2 ^ 32)).
      { apply rw_C8_cell in M2. rewrite Z.mod_small by (clear - RG; lia). exact M2. }
      assert (SCZ : forall D2, ds_strstart D2 = ds_strstart ds ->
                DS6u.ds6u_scalars m2 S p D2 -> DS6u.ds6u_scalars m3 S p (rk_post D2 (rk_mt ds))).
      { clear - MU3 CM CB M3 M4 M5 M6 S0 SH. intros D2 ES2 SC2. rewrite <- ES2 in CB.
        eapply fields_upd; [exact SC2 | reflexivity |].
        intros k o w v v' HL HV HV' C.
        do 30 (destruct k as [|k];
               [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                 first [ exact CM | exact CB
                       | eapply cell_munch; [exact C | exact MU3 | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                       | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                       | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ]
               | ]).   (*             speed: do 60 as two sentences *)
        do 30 (destruct k as [|k];
               [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
                 first [ exact CM | exact CB
                       | eapply cell_munch; [exact C | exact MU3 | lia | lia | cbn [disjoint_from]; repeat split; lia ]
                       | eapply cell_mod; [apply rw_C4_cell; eassumption | rewrite ?Z.add_0_r; reflexivity]
                       | eapply cell_mod; [apply rw_C8_cell; eassumption | rewrite ?Z.add_0_r; reflexivity] ]
               | ]).
        destruct k; cbn in HL; discriminate. }
      pose proof (SCZ (tr_init (set_gzhead (rk_mid ds z) 0)) eq_refl SCP) as SCQ.
      rewrite tr_init_gzhead, rk_post_gz in SCQ.
      eapply (srep_at_upd_gz0 m m3 L HA pv z _ ds (rk_end ds z) S p gh _ SAt0 MUB WMB DW DP DH).
      +rewrite F32.
        assert (EZ : zstrm_of_cs (rk_cs z (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1))
                     = mkZS 0 0 (if rk_wrap (ds_wrap ds) =? 2 then 0 else 1) Z_UNKNOWN MSG_NULL) by reflexivity.
        rewrite EZ. exact ZS3.
      +rewrite rk_end_gz. exact SCQ.
      +exact (arrays_post _ _ _ _ AR3).
      +exact PB3.
      +exact F26.
      +exact F22.
      +exact F23.
      +exact F24.
      +rewrite F25. reflexivity.
      +exact F27.
      +exact F28.
      +exact F29.
      +exact F30.
      +exact F31.
      +exact (tree_lens_post _ _ TLP).
      +exact RGd.
      +exact DZd.
      +exact DBd.
      +exact DId.
  Qed.

  Theorem deflateResetKeep_stmtU0_ok : ZdStmt2DU.deflateResetKeep_stmtU srep_def0.
  Proof.
    unfold ZdStmt2DU.deflateResetKeep_stmtU, ZdStmt2DU.zd_pre, ZdStmt2DU.U_DEFLATERESETKEEP.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA _ _.   (* r17c: the ghost bound; 1.4: no buffered input (the old level / matches guard is gone) *)
    unfold ZdStmtDU.ZD_STACK_U in LOSP.
    exact (deflateResetKeep_gen L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv z ds SR MI ST ltac:(lia) SP16 RA2 FRM SA).
  Qed.
End Reset.
