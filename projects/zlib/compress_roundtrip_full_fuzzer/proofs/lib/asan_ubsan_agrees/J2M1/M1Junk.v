(** * J2M1.M1Junk — M1's session faces from the JUNK entry (       ,           ; g-residue's        fit gap for
      minigzip S3: the M4 chain from gzio's entry reaches RT at deflateReset's state with malloc's junk installed)

    [RtGzK.setD_junkk k s0] is [s0] with a [Junk] installed: window, prev, match_start, prev_match and the tree
    fields init_block leaves.  M1's keep and end are about any state of its invariant, so only the start changes:
    - [sess_start_junk]: the invariant holds at [setD_junkk k s0], for [defl_new .. = Some s0] and any [k];
    - [m1_start_junk] (SF0) and [m1_start_junk_k] (any class kit): M1Start's proofs at the junk state, with
      RtGzK's [dsinv_init_k] / [treeinv_init_k] / [statzero_init_k]; the side facts read only fields the junk leaves
      at their reset values.
    The faces: [rt_sess_face_junk_cls] (M1_face from the junk entry) and [rt_sess_calls_junk_cls] (the quiet call,
    FIN1 and FIN2 of M1Quiet / M1QuietW / M1QuietCode after any run from the junk entry), per class, and for every
    configuration given level 0's two pieces. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtGzK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Start M1End M1Keep3 M1ClsHR M1Kit M1HuffCalls M1RleCalls M1FaceHR
  M1Quiet M1QuietHR M1QuietCode M1QuietW.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The junk start and the junk faces, any invariant *)

Definition sess_start_junk (inv : Z -> DSt -> list Z -> Prop) (cls : Z -> Z -> bool) (b : bool) : Prop :=
  forall level wbits strategy s0 (k : Junk), cls level strategy = b -> (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some s0 -> inv wbits (setD_junkk k s0) [].

(** M1_face's statement with the run starting at the junk entry. *)
Definition rt_sess_face_junk_cls (cls : Z -> Z -> bool) (b : bool) (ok : rt_op -> Prop) : Prop :=
  forall (level wbits strategy : Z) (s0 : DSt) (k : Junk) (ops : list rt_op) (codes : list Z) (t : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some s0 ->
    Forall ok ops ->
    rt_run ops (setD_junkk k s0) = Some (codes, t) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (rt_fed ops) < ZR_MAX_INPUT ->
    zlen (zs_out (d_strm t)) <= 4294967290 ->
    zr_inflate Z_NO_FLUSH wbits (zlen (rt_fed ops)) (zs_out (d_strm t)) = Some (rt_fed ops).

Theorem sess_face_junk : forall ok inv ended cls b, sess_start_junk inv cls b -> sess_keep ok inv ended ->
  sess_end ended -> rt_sess_face_junk_cls cls b ok.
Proof.
  intros ok inv ended cls b Hs Hk He level wbits strategy s0 k ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  pose proof (Hs level wbits strategy s0 k Hc Hw Hnew) as I0.
  destruct (sess_run ok inv ended Hk wbits ops (setD_junkk k s0) [] codes t Hok I0 Hrun) as (_ & Hend).
  exact (He wbits t (rt_fed ops) Hw (Hend Hlast) Hcap Hout).
Qed.

(** The three Z_FINISH-call facts at a state [t] (M1Quiet's quiet call, M1QuietW's FIN1, M1QuietCode's FIN2). *)
Definition QuietCall (t : DSt) : Prop :=
  forall extra ao c t1, m1_op (RtCall extra ao Z_FINISH) ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) ->
    rt_op_step (RtCall extra ao Z_FINISH) t = DfRet c t1 -> zs_availout (d_strm t1) = ao -> c = Z_STREAM_END.

Definition Fin1Call (t : DSt) : Prop :=
  forall extra ao c t1, m1_op (RtCall extra ao Z_FINISH) -> d_status t <> FINISH_STATE ->
    rt_op_step (RtCall extra ao Z_FINISH) t = DfRet c t1 ->
    zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t)) < zlen (zs_out (d_strm t1)).

Definition Fin2Call (t : DSt) : Prop :=
  forall extra ao c t1, m1_op (RtCall extra ao Z_FINISH) ->
    (d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = []) ->
    rt_op_step (RtCall extra ao Z_FINISH) t = DfRet c t1 ->
    c = Z_STREAM_END \/ (c = Z_OK /\ zs_availout (d_strm t1) = 0).

(** After any run of M1 calls from the junk entry, the next Z_FINISH call has all three. *)
Definition rt_sess_calls_junk_cls (cls : Z -> Z -> bool) (b : bool) : Prop :=
  forall (level wbits strategy : Z) (s0 : DSt) (k : Junk) (ops : list rt_op) (codes : list Z) (t : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some s0 ->
    Forall m1_op ops ->
    rt_run ops (setD_junkk k s0) = Some (codes, t) ->
    QuietCall t /\ Fin1Call t /\ Fin2Call t.

Theorem sess_calls_junk : forall inv ended cls b, sess_start_junk inv cls b -> sess_keep m1_op inv ended ->
  quiet_at inv -> fin1_at inv -> rt_sess_calls_junk_cls cls b.
Proof.
  intros inv ended cls b Hs Hk Hq Hf level wbits strategy s0 k ops codes t Hc Hw Hnew Hok Hrun.
  pose proof (Hs level wbits strategy s0 k Hc Hw Hnew) as I0.
  destruct (sess_run m1_op inv ended Hk wbits ops (setD_junkk k s0) [] codes t Hok I0 Hrun) as (It & _).
  split; [|split].
  - intros extra ao c t1 (Hx & Hao & _) Hnd E Eav.
    destruct (Hq wbits t ([] ++ rt_fed ops) extra ao c t1 It Hx Hnd Hao E) as [Ec | Ea]; [exact Ec | lia].
  - intros extra ao c t1 (Hx & Hao & _) Hst E.
    exact (Hf wbits t ([] ++ rt_fed ops) extra ao c t1 ltac:(destruct Hw; lia) It Hx Hst Hao E).
  - intros extra ao c t1 (Hx & Hao & _) Hnd E.
    exact (fin2_of_quiet inv Hq wbits t ([] ++ rt_fed ops) extra ao c t1 It Hx Hnd Hao E).
Qed.

(** ** 2. The junk start, class SF0 *)

Theorem m1_start_junk : sess_start_junk m1_inv m1_sf0_b true.
Proof.
  intros level wbits strategy t0 k Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_sf0_b in Hcls. apply andb_prop in Hcls. destruct Hcls as [Hl1 Hs0].
  apply Z.leb_le in Hl1.
  assert (Hso : m1_strat_ok strategy).
  { revert Hs0. unfold m1_strat_ok.
    destruct (Z.eqb_spec strategy 0); [intros _; left; assumption|].
    destruct (Z.eqb_spec strategy Z_FILTERED); [intros _; right; left; assumption|].
    destruct (Z.eqb_spec strategy Z_FIXED); [intros _; right; right; assumption|].
    cbn [orb]. intros H; discriminate H. }
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Lg : dg_level g = zdefl_level level) by (unfold g; cbn [dg_level defl_geom_wrap]; apply m1_zdefl_idem).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  split; [exact (m1_wb_ok_1531 _ Hw)|]. left. unfold m1_init. rewrite Wg.
  set (s := setD_junkk k (deflate_reset g (m1_wrap wbits))).
  assert (Ecf : d_cfg s = g) by reflexivity.
  assert (Ewr : d_wrap s = m1_wrap wbits) by reflexivity.
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [exact Ewr|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split.
  - rewrite Ecf. apply (dsinv_init_k g _ _ (m1_wrap wbits) k [] s (m1_geom2 _ _ _)).
    all: first [ reflexivity
               | (vm_compute; reflexivity)
               | (destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute;
                  reflexivity)
               | constructor ].
  - split.
    { rewrite Ecf. split; [apply m1_geom2|].
      split; [rewrite Lg; lia|].
      (* D3 (a) (mmap-port): memLevel 8's 49149 is within memory level 9's bound *)
      split; [exact Hso | first [ (unfold g; vm_compute; discriminate) | (vm_compute; discriminate) | lia ]]. }
    split; [destruct Hw as [-> | ->]; reflexivity|].
    assert (HTI : ZRTreeInv (d_ts s)) by exact (treeinv_init_k k).
    assert (HSZ : ts_optlen (d_ts s) = 0 /\ ts_statlen (d_ts s) = 0) by exact (statzero_init_k k).
    assert (Eml : ls_matchlen (d_ls s) = 2) by reflexivity.
    assert (Epl : ls_prevlen (d_ls s) = 2) by reflexivity.
    assert (Ema : ls_matchavail (d_ls s) = 0) by reflexivity.
    assert (Ebs : ls_blockstart (d_ls s) = 0) by reflexivity.
    rewrite Ecf. split; [|split; [|constructor]].
    + intros _. refine (conj HTI (conj (proj1 HSZ) (conj (proj2 HSZ) (conj (Forall_nil _) (conj _ (conj _ (Forall_nil _))))))).
      * unfold FarPend. rewrite Eml. intros H. unfold MIN_MATCH in H. discriminate H.
      * unfold SldInv. rewrite Ebs. intros H. lia.
    + intros _. split; [unfold BsFloor; rewrite Ebs; intros H; lia|].
      split; [unfold DfSide; rewrite Ema, Epl, Eml; unfold MIN_MATCH; split; [reflexivity | split; lia]|].
      exact (conj HTI HSZ).
Qed.

(** ** 3. The junk start, any class kit (huff, rle) *)

Theorem m1_start_junk_k : forall DI X, sess_start_junk (m1_inv_k DI X) (m1_x_b X) true.
Proof.
  intros DI X level wbits strategy t0 k Hcls Hw Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hnew].
  injection Hnew as <-.
  destruct (m1_init2 level wbits strategy g Hw Eg) as (-> & Hlv & Hst).
  unfold m1_x_b in Hcls. apply andb_prop in Hcls. destruct Hcls as [Hl1 Hs0].
  apply Z.leb_le in Hl1. apply Z.eqb_eq in Hs0.
  set (g := defl_geom_wrap (m1_wrap wbits) (zdefl_level level) 15 8 strategy).
  assert (Lg : dg_level g = zdefl_level level) by (unfold g; cbn [dg_level defl_geom_wrap]; apply m1_zdefl_idem).
  assert (Wg : dg_wrap g = m1_wrap wbits) by reflexivity.
  split; [exact (m1_wb_ok_1531 _ Hw)|]. left. unfold m1_init_k. rewrite Wg.
  set (s := setD_junkk k (deflate_reset g (m1_wrap wbits))).
  assert (Ecf : d_cfg s = g) by reflexivity.
  assert (Ewr : d_wrap s = m1_wrap wbits) by reflexivity.
  split; [destruct Hw as [-> | ->]; reflexivity|].
  split; [exact Ewr|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split.
  - rewrite Ecf. apply (dsinv_init_k g _ _ (m1_wrap wbits) k [] s (m1_geom2 _ _ _)).
    all: first [ reflexivity
               | (vm_compute; reflexivity)
               | (destruct Hw as [-> | ->]; split; intros H; vm_compute in H; try discriminate H; vm_compute;
                  reflexivity)
               | constructor ].
  - split.
    { rewrite Ecf. split; [apply m1_geom2|].
      split; [rewrite Lg; lia|]. split; [exact Hs0 | first [ (unfold g; vm_compute; discriminate) | (vm_compute; discriminate) | lia ]]. }
    split; [destruct Hw as [-> | ->]; reflexivity|].
    assert (HTI : ZRTreeInv (d_ts s)) by exact (treeinv_init_k k).
    assert (HSZ : ts_optlen (d_ts s) = 0 /\ ts_statlen (d_ts s) = 0) by exact (statzero_init_k k).
    assert (Epl : ls_prevlen (d_ls s) = 2) by reflexivity.
    assert (Eml : ls_matchlen (d_ls s) = 2) by reflexivity.
    assert (Ema : ls_matchavail (d_ls s) = 0) by reflexivity.
    assert (Ebs : ls_blockstart (d_ls s) = 0) by reflexivity.
    rewrite Ecf.
    split; [unfold BsFloor; rewrite Ebs; intros H; lia|].
    split; [unfold DfSide; rewrite Ema, Epl, Eml; unfold MIN_MATCH; split; [reflexivity | split; lia]|].
    exact (conj HTI HSZ).
Qed.

(** ** 4. The faces per class *)

Theorem m1_face_junk_sf0 : rt_sess_face_junk_cls m1_sf0_b true m1_op.
Proof. exact (sess_face_junk m1_op m1_inv m1_ended m1_sf0_b true m1_start_junk m1_keep m1_end). Qed.

Theorem m1_face_junk_h : rt_sess_face_junk_cls (m1_x_b Z_HUFFMAN_ONLY) true m1_op.
Proof.
  exact (sess_face_junk m1_op m1_inv_h m1_ended _ true (m1_start_junk_k DIH Z_HUFFMAN_ONLY (* D3 (a) *)) m1_keep_h m1_end).
Qed.

Theorem m1_face_junk_r : rt_sess_face_junk_cls (m1_x_b Z_RLE) true m1_op.
Proof. exact (sess_face_junk m1_op m1_inv_r m1_ended _ true (m1_start_junk_k DsInvR Z_RLE) m1_keep_r m1_end). Qed.

Theorem m1_calls_junk_sf0 : rt_sess_calls_junk_cls m1_sf0_b true.
Proof. exact (sess_calls_junk m1_inv m1_ended m1_sf0_b true m1_start_junk m1_keep m1_quiet m1_fin1). Qed.

Theorem m1_calls_junk_h : rt_sess_calls_junk_cls (m1_x_b Z_HUFFMAN_ONLY) true.
Proof.
  exact (sess_calls_junk m1_inv_h m1_ended _ true (m1_start_junk_k DIH Z_HUFFMAN_ONLY (* D3 (a) *)) m1_keep_h m1_quiet_h_at
           m1_fin1_h_at).
Qed.

Theorem m1_calls_junk_r : rt_sess_calls_junk_cls (m1_x_b Z_RLE) true.
Proof.
  exact (sess_calls_junk m1_inv_r m1_ended _ true (m1_start_junk_k DsInvR Z_RLE) m1_keep_r m1_quiet_r_at
           m1_fin1_r_at).
Qed.

(** ** 5. Every configuration, given level 0's piece *)

(** deflateInit2's arguments split into SF0, huff, rle and level 0 (M1ClsHR's [m1_face_rest_of], for any
    statement over the class predicate). *)
Lemma cls_split : forall level wbits strategy s0,
  (wbits = 15 \/ wbits = 31) -> defl_new level Z_DEFLATED wbits 8 strategy = Some s0 ->
  m1_sf0_b level strategy = false ->
  m1_l0_b level strategy = true \/ m1_x_b Z_HUFFMAN_ONLY level strategy = true \/ m1_x_b Z_RLE level strategy = true.
Proof.
  intros level wbits strategy s0 Hw Hnew Hc.
  assert (Hargs : 0 <= zdefl_level level <= 9 /\ 0 <= strategy <= 4).
  { pose proof Hnew as Hn. unfold defl_new in Hn.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hn].
    destruct (m1_init2 level wbits strategy g Hw Eg) as (_ & A & B). split; assumption. }
  destruct Hargs as [Hlv Hst].
  destruct (Z.eqb_spec (zdefl_level level) 0) as [E0|E0].
  - left. unfold m1_l0_b. rewrite E0. reflexivity.
  - assert (Hl1 : (1 <=? zdefl_level level) = true) by (apply Z.leb_le; lia).
    unfold m1_sf0_b in Hc. rewrite Hl1 in Hc. cbn [andb] in Hc.
    destruct (Z.eqb_spec strategy Z_HUFFMAN_ONLY) as [E2|E2].
    + right. left. unfold m1_x_b. rewrite Hl1, E2, Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec strategy Z_RLE) as [E3|E3].
      * right. right. unfold m1_x_b. rewrite Hl1, E3, Z.eqb_refl. reflexivity.
      * exfalso. revert Hc. unfold Z_FILTERED, Z_FIXED in *. unfold Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec strategy 0); destruct (Z.eqb_spec strategy 1); destruct (Z.eqb_spec strategy 4);
          cbn [orb]; intros Hc; first [discriminate Hc | lia].
Qed.

Definition M1_face_junk : Prop := rt_sess_face_junk_cls (fun _ _ => true) true m1_op.
Definition M1_calls_junk : Prop := rt_sess_calls_junk_cls (fun _ _ => true) true.

Theorem m1_face_junk_all : rt_sess_face_junk_cls m1_l0_b true m1_op -> M1_face_junk.
Proof.
  intros HL level wbits strategy s0 k ops codes t _ Hw Hnew.
  destruct (m1_sf0_b level strategy) eqn:Ec.
  - exact (m1_face_junk_sf0 level wbits strategy s0 k ops codes t Ec Hw Hnew).
  - destruct (cls_split level wbits strategy s0 Hw Hnew Ec) as [E | [E | E]].
    + exact (HL level wbits strategy s0 k ops codes t E Hw Hnew).
    + exact (m1_face_junk_h level wbits strategy s0 k ops codes t E Hw Hnew).
    + exact (m1_face_junk_r level wbits strategy s0 k ops codes t E Hw Hnew).
Qed.

Theorem m1_calls_junk_all : rt_sess_calls_junk_cls m1_l0_b true -> M1_calls_junk.
Proof.
  intros HL level wbits strategy s0 k ops codes t _ Hw Hnew.
  destruct (m1_sf0_b level strategy) eqn:Ec.
  - exact (m1_calls_junk_sf0 level wbits strategy s0 k ops codes t Ec Hw Hnew).
  - destruct (cls_split level wbits strategy s0 Hw Hnew Ec) as [E | [E | E]].
    + exact (HL level wbits strategy s0 k ops codes t E Hw Hnew).
    + exact (m1_calls_junk_h level wbits strategy s0 k ops codes t E Hw Hnew).
    + exact (m1_calls_junk_r level wbits strategy s0 k ops codes t E Hw Hnew).
Qed.
