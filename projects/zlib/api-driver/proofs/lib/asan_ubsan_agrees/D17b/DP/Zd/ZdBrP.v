(*         (Part D, ZD_P_SMALLS,           ): the P twin of             (            's;                        ):
   _tr_init's E1 contract as an evt lemma in the shape the `call` tactic takes, through        's D6P/TrInit6p
   (tr_init_run6p_ok over BR6p / BRi6p; the plain build has no UBT premise), and the two null checksum calls
   (adler32 / crc32 with buf = Z_NULL) through mmap-port's DP/Ck/CkStmtDP (the plain frames: adler32 32 bytes,
   crc32 80). The U text's comment follows. *)
(* (U)              (Part D A-lib,           ): the E1 contracts of the deflate internals the small calls make, as DU evt
   lemmas in the shape the `call` tactic takes. D6U/TrApi6u states _tr_init (and _tr_flush_bits) over the DU image as
   msteps runs with the BR6u relation (E1/BitsLib.BR: the struct's fields and arrays, the pending buffer, writes only
   inside a franges list, memory only grows); CkP/BridgeKit's evt_of_msteps_mkR turns such a run into an evt, and the
   lemmas here turn srep_def's DS6p facts into BR6u and back. Also the two null checksum calls (adler32 / crc32 with
   buf = Z_NULL) without DU/Ck/CkCallDU's [img_hi <= lo] premise: the free stack survives a run that only grows memory
   (stk_grows). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk Frame Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP CkCallDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* waddr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel BitsLib SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TreesApi6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Module OF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.
Module OH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.
Module OR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** generic facts *)

Lemma list_upd_same : forall {A} (l : list A) k d, MemRel.list_upd l k (nth k l d) = l.
Proof.
  intros A l. induction l as [|x l IH]; intros k d; [destruct k; reflexivity|].
  destruct k as [|k]; cbn [MemRel.list_upd nth]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

(** outside the image the view is the overlay (r14: below img_lo as well as above img_hi) *)
Lemma wview_out : forall (m : mem) a, 0 <= a < 2^64 -> (a + 1 <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  wview psegs m (wa a) = m (wa a).
Proof. intros m a Ha Ho. apply ref_wview_overlay. rewrite wa_unsigned by lia. exact Ho. Qed.

(** outside the image a writable byte is defined in the overlay *)
Lemma mapped_of_wr : forall (m : mem) a n, wr_at psegs m a n -> ((0 < a /\ a + n <= AddrP.img_lo) \/ AddrP.img_hi <= a) ->
  MemRel.mapped m a n.
Proof.
  intros m a n (A0 & AN & W) Ha x Hx.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
  pose proof (W (bv_unsigned x - a) ltac:(lia)) as Wx.
  replace (a + (bv_unsigned x - a)) with (bv_unsigned x) in Wx by lia.
  rewrite wview_out in Wx by lia. unfold wa in Wx. rewrite Z_to_bv_bv_unsigned in Wx. exact Wx.
Qed.

(** the free stack survives a change that only grows memory and keeps writability (its bytes are read from the overlay
    or, where the overlay has none, from the image, which does not change) *)
Lemma stk_grows : forall (m m' : mem) lo hi, stk psegs m lo hi -> OS.mem_grows m m' -> wmono psegs m m' -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) G WM. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [W (b & Hb)]. split; [exact (WM _ W)|].
  unfold mrd in *. destruct (m' (wa a)) as [b'|] eqn:E'; [exists b'; reflexivity|].
  destruct (m (wa a)) as [b0|] eqn:E; [exfalso; apply (G (wa a)); [rewrite E; discriminate | exact E'] | exists b; exact Hb].
Qed.

(** the writes of an E1 struct contract: the state struct and the pending buffer *)
Definition brF (S PB PBL : Z) : MemRel.franges := [(S, DSLayout.dsl_SIZE); (PB, PBL)].

Lemma munch_of_agree : forall (m m' : mem) S PB PBL, MemRel.agree_out (brF S PB PBL) m m' ->
  munch [(S, S + DSLayout.dsl_SIZE); (PB, PB + PBL)] m m'.
Proof.
  intros m m' S PB PBL AG x Hx. apply AG. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
  cbn [MemRel.in_franges brF]. intros [H|[H|[]]]; [exact (H1 H) | exact (H2 H)].
Qed.

Lemma brh_of : forall S p PBL, 0 <= S -> S + DSLayout.dsl_SIZE <= 2^63 -> 0 <= DSLayout.p_pending_buf p ->
  DSLayout.p_pending_buf p + PBL <= 2^63 ->
  (S + DSLayout.dsl_SIZE <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + PBL <= S) ->
  BitsLib.BRH (brF S (DSLayout.p_pending_buf p) PBL) S p PBL.
Proof.
  intros S p PBL H0 H1 H2 H3 H4. unfold BitsLib.BRH, brF, DSLayout.dsl_SIZE in *.
  split; [lia|]. split; [lia|]. split; [exact H4|].
  split; [apply MemRel.sub_franges_here; lia|]. split; [apply MemRel.sub_franges_here; lia|].
  split; [apply MemRel.sub_franges_here; lia|].
  apply MemRel.sub_franges_later. apply MemRel.sub_franges_here; lia.
Qed.

(** srep_def's DS6p facts as BR6u at the call's memory (mem0 = m, no write yet) *)
Lemma br_of_du : forall (m : mem) S p ds,
  DS6p.ds6p_scalars m S p ds -> DS6p.ds6p_arrays m S ds -> tree_lens ds -> DS6p.ds6p_pendA m p ds ->
  wr_at psegs m S DS6p.ds6p_SIZE -> wr_at psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  ((0 < S /\ S + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= S) ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
   \/ AddrP.img_hi <= DSLayout.p_pending_buf p) ->
  TreesApi6p.BR6p (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) m S p (arr_len (ds_pending_buf ds)) m ds.
Proof.
  intros m S p ds SC AR TL PB WS WB IS IP. unfold BitsLib.BR.
  split; [exact SC|]. split; [exact AR|]. split; [exact TL|]. split; [exact PB|]. split; [reflexivity|].
  split; [apply MemRel.agree_out_refl|].
  split; [apply mapped_of_wr; [exact WS | exact IS]|]. split; [apply mapped_of_wr; [exact WB | exact IP]|].
  intros x Hx. exact Hx.
Qed.

(** _tr_init's PRE leaves the six fields it sets free *)
Lemma bri_of_br : forall F (mem0 : mem) S p PBL (m : mem) ds,
  TreesApi6p.BR6p F mem0 S p PBL m ds -> TrInit6p.BRi6p F mem0 S p PBL m ds.
Proof.
  intros F mem0 S p PBL m ds (A & B & C & D & E & G & H & I & J).
  split; [|exact (conj B (conj C (conj D (conj E (conj G (conj H (conj I J)))))))].
  exists (nth 37 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 39 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 40 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 42 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 43 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 45 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0).
  unfold TrInit6p.dvals6p. cbv beta iota zeta. rewrite !list_upd_same. exact A.
Qed.

(** back from BR6u after the run: the writes stay in the struct and the pending buffer, memory only grows, and the
    new state's DS6p facts *)
Lemma du_of_br : forall (m m' : mem) S p ds ds',
  TreesApi6p.BR6p (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) m S p (arr_len (ds_pending_buf ds)) m' ds' ->
  ((0 < S /\ S + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= S) ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
   \/ AddrP.img_hi <= DSLayout.p_pending_buf p) ->
  mem_inv psegs m ->
  munch [(S, S + DS6p.ds6p_SIZE); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m'
  /\ OS.mem_grows m m' /\ wmono psegs m m' /\ mem_inv psegs m'
  /\ DS6p.ds6p_scalars m' S p ds' /\ DS6p.ds6p_arrays m' S ds' /\ tree_lens ds' /\ DS6p.ds6p_pendA m' p ds'
  /\ arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds).
Proof.
  intros m m' S p ds ds' (A & B & C & D & E & G & H & I & J) IS IP MI.
  pose proof (munch_of_agree m m' S _ _ G) as MU. unfold DSLayout.dsl_SIZE in MU. unfold DS6p.ds6p_SIZE in IS.
  split; [exact MU|]. split; [exact J|]. split; [apply mem_grows_wmono; exact J|].
  split; [eapply (mem_inv_munch _ m m' MI MU); intros a Ha; cbn [outside]; repeat split; lia|].
  split; [exact A|]. split; [exact B|]. split; [exact C|].
  split; [unfold DS6p.ds6p_pendA; rewrite E; exact D | exact E].
Qed.

(** the registers _tr_init keeps: all but a0 .. a7 *)
Lemma keep_ti_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                           y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  (forall r : reg, SymEx2Tac.reg_in r TrInit6p.TI_CLOB = false ->
     OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) r
     = OP.getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) r) ->
  y1 = x1 /\ y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y5 = x5 /\ y6 = x6 /\ y7 = x7 /\ y8 = x8 /\ y9 = x9
  /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21 /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26
  /\ y27 = x27 /\ y28 = x28 /\ y29 = x29 /\ y30 = x30 /\ y31 = x31.
Proof.
  intros. repeat split;
  [ exact (H (Z_to_bv 5 1) eq_refl) | exact (H (Z_to_bv 5 2) eq_refl) | exact (H (Z_to_bv 5 3) eq_refl)
  | exact (H (Z_to_bv 5 4) eq_refl) | exact (H (Z_to_bv 5 5) eq_refl) | exact (H (Z_to_bv 5 6) eq_refl)
  | exact (H (Z_to_bv 5 7) eq_refl) | exact (H (Z_to_bv 5 8) eq_refl) | exact (H (Z_to_bv 5 9) eq_refl)
  | exact (H (Z_to_bv 5 18) eq_refl) | exact (H (Z_to_bv 5 19) eq_refl) | exact (H (Z_to_bv 5 20) eq_refl)
  | exact (H (Z_to_bv 5 21) eq_refl) | exact (H (Z_to_bv 5 22) eq_refl) | exact (H (Z_to_bv 5 23) eq_refl)
  | exact (H (Z_to_bv 5 24) eq_refl) | exact (H (Z_to_bv 5 25) eq_refl) | exact (H (Z_to_bv 5 26) eq_refl)
  | exact (H (Z_to_bv 5 27) eq_refl) | exact (H (Z_to_bv 5 28) eq_refl) | exact (H (Z_to_bv 5 29) eq_refl)
  | exact (H (Z_to_bv 5 30) eq_refl) | exact (H (Z_to_bv 5 31) eq_refl) ].
Qed.

(* ===================================================================== *)
(** ** _tr_init(s) *)

(** the call's post, in the shape [call] / [post_call] take: back at ra, a0 .. a7 free, the rest kept; memory changed
    only in the struct and the pending buffer; the DS6p facts of [tr_init ds] *)
Lemma tr_init_evt : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) S p ds
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  DS6p.ds6p_scalars m S p ds -> DS6p.ds6p_arrays m S ds -> tree_lens ds -> DS6p.ds6p_pendA m p ds ->
  wr_at psegs m S DS6p.ds6p_SIZE -> wr_at psegs m (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  ((0 < S /\ S + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + DS6p.ds6p_SIZE <= 2^47 -> S mod 8 = 0 ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
   \/ AddrP.img_hi <= DSLayout.p_pending_buf p) ->
  DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47 ->
  (S + DS6p.ds6p_SIZE <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= S) ->
  0 < DSLayout.p_window p -> 0 < DSLayout.p_strm p -> DSLayout.p_strm p mod 8 = 0 ->
  mem_inv psegs m -> OH.ret_ok x1 -> x10 = Z_to_bv 64 S ->
  evt psegs (fun ms' => exists (y10 y11 y12 y13 y14 y15 y16 y17 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F x1 fc None m' (seg_rom psegs)
      /\ munch [(S, S + DS6p.ds6p_SIZE); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds))] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m' /\ OS.mem_grows m m'
      /\ DS6p.ds6p_scalars m' S p (tr_init ds) /\ DS6p.ds6p_arrays m' S (tr_init ds) /\ tree_lens (tr_init ds)
      /\ DS6p.ds6p_pendA m' p (tr_init ds) /\ arr_len (ds_pending_buf (tr_init ds)) = arr_len (ds_pending_buf ds))
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f__tr_init) fc None m (seg_rom psegs)).
Proof.
  intros F fc m S p ds x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    SC AR TL PB WS WB IS SH S8 IP PH DJ PW PS PS8 MI RET E10.
  subst x10. unfold DS6p.ds6p_SIZE in *.
  set (R0 := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 S) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  assert (HB : BitsLib.BRH (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) S p (arr_len (ds_pending_buf ds)))
    by (apply brh_of; unfold DSLayout.dsl_SIZE; lia).
  assert (HS : MemRel.sub_franges (brF S (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds))) S DSLayout.dsl_SIZE)
    by (apply MemRel.sub_franges_here; lia).
  pose proof (br_of_du m S p ds SC AR TL PB WS WB IS IP) as BR0.
  destruct (@TrInit6p.tr_init_run6p_ok (OP.mkFP F fc) _ m m S p _ ds x1 R0 HB HS RET (bri_of_br _ _ _ _ _ _ _ BR0)
              eq_refl eq_refl) as (R' & m' & RUN & BR' & KEEP).
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. subst R0. apply keep_ti_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  destruct (du_of_br m m' S p ds (tr_init ds) BR' IS IP MI) as (MU & G & WM & MI' & SC' & AR' & TL' & PB' & LEN').
  exists y10, y11, y12, y13, y14, y15, y16, y17, m'.
  split; [reflexivity|]. unfold DS6p.ds6p_SIZE.
  repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(** the same with the pending buffer's length a parameter and the struct's size a literal, so a caller's write-set
    reasoning (lia over the caller's own atoms) sees the same terms *)
Lemma tr_init_evtL : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) S p ds PBL
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  arr_len (ds_pending_buf ds) = PBL ->
  DS6p.ds6p_scalars m S p ds -> DS6p.ds6p_arrays m S ds -> tree_lens ds -> DS6p.ds6p_pendA m p ds ->
  wr_at psegs m S 5968 -> wr_at psegs m (DSLayout.p_pending_buf p) PBL ->
  ((0 < S /\ S + 5968 <= AddrP.img_lo) \/ AddrP.img_hi <= S) -> S + 5968 <= 2^47 -> S mod 8 = 0 ->
  ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + PBL <= AddrP.img_lo)
   \/ AddrP.img_hi <= DSLayout.p_pending_buf p) ->
  DSLayout.p_pending_buf p + PBL <= 2^47 ->
  (S + 5968 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + PBL <= S) ->
  0 < DSLayout.p_window p -> 0 < DSLayout.p_strm p -> DSLayout.p_strm p mod 8 = 0 ->
  mem_inv psegs m -> OH.ret_ok x1 -> x10 = Z_to_bv 64 S ->
  evt psegs (fun ms' => exists (y10 y11 y12 y13 y14 y15 y16 y17 : word) (m' : mem),
      ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F x1 fc None m' (seg_rom psegs)
      /\ munch [(S, S + 5968); (DSLayout.p_pending_buf p, DSLayout.p_pending_buf p + PBL)] m m'
      /\ wmono psegs m m' /\ mem_inv psegs m' /\ OS.mem_grows m m'
      /\ DS6p.ds6p_scalars m' S p (tr_init ds) /\ DS6p.ds6p_arrays m' S (tr_init ds) /\ tree_lens (tr_init ds)
      /\ DS6p.ds6p_pendA m' p (tr_init ds) /\ arr_len (ds_pending_buf (tr_init ds)) = PBL)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrP.f__tr_init) fc None m (seg_rom psegs)).
Proof.
  intros F fc m S p ds PBL x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    EL. subst PBL. exact (tr_init_evt F fc m S p ds x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                                     x23 x24 x25 x26 x27 x28 x29 x30 x31).
Qed.

(* ===================================================================== *)
(** ** adler32 / crc32 with buf = Z_NULL *)

(** CkCallDU's ck_post, the free stack kept by growth (no [img_hi <= lo]) *)
Lemma adler32_null_evtG : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> lo + 32 <= usp -> usp < 2^64 -> mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F ra fc None m' (seg_rom psegs)
      /\ munch [(usp - 32, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_adler32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST LO U64 MI RET. pose proof (proj1 ST) as LO0.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (CkStmtDP.ck_adler32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 32) 32%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 AddrP.f_adler32 = (((waddr! AddrP.f_adler32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. rewrite CkCallDP.gr10 in G10. subst R0. apply CkCallDP.keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  destruct FM as [FE G].
  pose proof (munch_of_frame_mod m m' _ (conj FE G)) as [MU WM]. cbn [fm_ivs map fst snd] in MU.
  rewrite unsigned_lit in MU by lia. replace (usp - 32 + 32) with usp in MU by lia.
  do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
  split; [|eapply stk_grows; [exact ST | exact G | exact WM]].
  eapply (mem_inv_window psegs _ m m' MI MU). intros x Hx. cbn [outside] in Hx.
  assert (Hr : usp - 32 <= bv_unsigned x < usp).
  { destruct (Z_le_dec (usp - 32) (bv_unsigned x)) as [A|A].
    - destruct (Z_lt_dec (bv_unsigned x) usp) as [B|B]; [lia|].
      exfalso. apply Hx. split; [lia | exact I].
    - exfalso. apply Hx. split; [lia | exact I]. }
  destruct ST as (_ & _ & SW). destruct (SW (bv_unsigned x) ltac:(lia)) as [W _]. unfold wa in W.
  rewrite Z_to_bv_bv_unsigned in W. exact W.
Qed.

Lemma crc32_null_evtG : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc) ->
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> lo + 80 <= usp -> usp < 2^64 -> mem_inv psegs m -> OH.ret_ok ra ->
  evt psegs (fun ms' => exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F ra fc None m' (seg_rom psegs)
      /\ munch [(usp - 80, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_crc32) fc None m (seg_rom psegs)).
Proof.
  intros F fc CK ra usp lo m gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.
  intros ST LO U64 MI RET. pose proof (proj1 ST) as LO0.
  set (R0 := mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  pose proof (CkStmtDP.ck_crc32_null CK R0 m (seg_rom psegs) ra usp eq_refl RET eq_refl eq_refl ltac:(lia)
                ltac:(apply (store_ok_of_stk m lo usp (usp - 80) 80%nat ST); lia)) as Y.
  destruct Y as (R' & m' & RUN & G10 & KCS & FM).
  assert (EPC : Z_to_bv 64 AddrP.f_crc32 = (((waddr! AddrP.f_crc32))%bv : word)) by (apply bv_eq; reflexivity). rewrite EPC.
  eapply (evt_of_msteps_mkR psegs _ R0 F _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact RUN|].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER'.
  subst R'. rewrite CkCallDP.gr10 in G10. subst R0. apply CkCallDP.keeps_cs_mkR in KCS.
  destruct KCS as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->). subst y10.
  destruct FM as [FE G].
  pose proof (munch_of_frame_mod m m' _ (conj FE G)) as [MU WM]. cbn [fm_ivs map fst snd] in MU.
  rewrite unsigned_lit in MU by lia. replace (usp - 80 + 80) with usp in MU by lia.
  do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|].
  split; [|eapply stk_grows; [exact ST | exact G | exact WM]].
  eapply (mem_inv_window psegs _ m m' MI MU). intros x Hx. cbn [outside] in Hx.
  assert (Hr : usp - 80 <= bv_unsigned x < usp).
  { destruct (Z_le_dec (usp - 80) (bv_unsigned x)) as [A|A].
    - destruct (Z_lt_dec (bv_unsigned x) usp) as [B|B]; [lia|].
      exfalso. apply Hx. split; [lia | exact I].
    - exfalso. apply Hx. split; [lia | exact I]. }
  destruct ST as (_ & _ & SW). destruct (SW (bv_unsigned x) ltac:(lia)) as [W _]. unfold wa in W.
  rewrite Z_to_bv_bv_unsigned in W. exact W.
Qed.
