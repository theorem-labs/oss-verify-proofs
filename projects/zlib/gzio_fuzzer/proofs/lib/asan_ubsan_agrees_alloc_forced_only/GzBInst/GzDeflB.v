(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA Zg_defl_ifaceA Z_fwA Z_deflateA Zlib_iface ZA_env Z_defl_iface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB ArtKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzDeflCallsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Zrd DAB_Stmt4 DAB_Q2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBInst Require Import GzEnvB GzZrdB GzFqB.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := MallocRep.wz.

Local Notation mem := (word -> option byte).

(** DInstance's call record and deflate, over a stream record's model state [dx] and a setter [sdx]. *)
Definition dcallA (c : cstrm) (inb : list Z) (ao : Z) : ZCall :=
  mkZCall (map (fun v => v mod 256) inb) ao (zstrm_of_cs c).
Definition call_strmA (c : cstrm) (inb : list Z) (ao : Z) : cstrm := cstrm_of_call (dcallA c inb ao).

(* ------------------------------------------------------------------------- *)
(* The credit, in numbers                                                    *)
(* ------------------------------------------------------------------------- *)

(** W without the input (Wc): what [phi] counts. *)
Definition WcA (x : deflate_state) : Z := ds_sym_next x / 3 + ds_lookahead x + ds_match_available x.

Lemma za_W_split : forall x, za_W x = WcA x + cs_avail_in (ds_strm x).
Proof. intros x. unfold za_W, WcA. lia. Qed.

(** The entry: a call with [n] bytes of input needs at most [phi + n + 3 * forced] (C = 1). *)
Lemma wpre_le : forall Wc n fo, 0 <= n -> 0 <= fo ->
  (3 * (Wc + n) + 49149 * fo + 16382) / 16383 <= (3 * Wc + 16382) / 16383 + n + 3 * fo.
Proof.
  intros Wc n fo Hn Hf. set (q := (3 * Wc + 16382) / 16383).
  assert (Hq : 3 * Wc + 16382 < 16383 * (q + 1)).
  { unfold q. pose proof (Z.div_mod (3 * Wc + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc + 16382) 16383 ltac:(lia)) as B. lia. }
  apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

(** The refund: compress_fuzzer's spend [za_wpost] is at most the bytes used, the drop of [phi] and [3 * forced]. *)
Lemma wpost_le : forall Wc0 Wc1 u fo, 0 <= u -> 0 <= fo ->
  (3 * (Wc0 + u - Wc1) + 49149 * fo) / 16383
  <= u + (3 * Wc0 + 16382) / 16383 - (3 * Wc1 + 16382) / 16383 + 3 * fo.
Proof.
  intros Wc0 Wc1 u fo Hu Hf.
  set (q0 := (3 * Wc0 + 16382) / 16383). set (q1 := (3 * Wc1 + 16382) / 16383).
  assert (H0 : 16383 * q0 <= 3 * Wc0 + 16382 < 16383 * (q0 + 1)).
  { unfold q0. pose proof (Z.div_mod (3 * Wc0 + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc0 + 16382) 16383 ltac:(lia)) as B. lia. }
  assert (H1 : 16383 * q1 <= 3 * Wc1 + 16382 < 16383 * (q1 + 1)).
  { unfold q1. pose proof (Z.div_mod (3 * Wc1 + 16382) 16383 ltac:(lia)) as E.
    pose proof (Z.mod_pos_bound (3 * Wc1 + 16382) 16383 ltac:(lia)) as B. lia. }
  apply Z.lt_succ_r. apply Z.div_lt_upper_bound; [lia|]. nia.
Qed.

(** The forced flag is 0 or 1. *)
Lemma tail_forced_01 : forall t f, tail_forced t f = 0 \/ tail_forced t f = 1.
Proof. intros t f. unfold tail_forced. destruct (_ || _); auto. Qed.

Lemma loop_forced_01 : forall r pre f, loop_forced r pre f = 0 \/ loop_forced r pre f = 1.
Proof. intros [s [bs|]] pre f; unfold loop_forced; cbn [snd]; [left; reflexivity| apply tail_forced_01]. Qed.

Lemma strat_forced_01 : forall s f, strat_forced s f = 0 \/ strat_forced s f = 1.
Proof.
  intros s f. unfold strat_forced, slow_forced, fast_forced, huff_forced, rle_forced.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    first [left; reflexivity| apply loop_forced_01].
Qed.

Lemma defl_forced_01 : forall d f, defl_forced_core d f = 0 \/ defl_forced_core d f = 1.
Proof.
  intros d f. unfold defl_forced_core, fc_body, fc_hdr, fc_gz, fc_blocks.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [let '(_, _) := ?p in _] => destruct p as [? [?|]]
         end;
    first [left; reflexivity| apply strat_forced_01].
Qed.

(** One call's credit at the model (C = 1, phi = (3 * WcA + 16382) / 16383): the entry covers compress_fuzzer's [za_wpre], and compress_fuzzer's spend [za_wpost] fits the bytes used, the drop of phi and the drop of 3 * fqx.  The
    call state [x0] carries the input ([n] bytes); [x1] is the state deflate returns with [n - u] left; deflate
    keeps the level and the strategy ([HLSF]), so the slow walk is the same. *)
Lemma call_credit : forall inp x0 f n u,
  defl_pathgA4 inp f (deflate_core x0 f) x0 ->
  cs_avail_in (ds_strm x0) = n -> 0 <= u <= n -> cs_avail_in (ds_strm (fst (deflate_core x0 f))) = n - u ->
  slow_walk (fst (deflate_core x0 f)) = slow_walk x0 ->
  za_wpre x0 (defl_forced_core x0 f) <= (3 * WcA x0 + 16382) / 16383 + n + 3 * fqx x0 n f
  /\ za_wpost x0 (fst (deflate_core x0 f)) (defl_forced_core x0 f)
     <= u + (3 * WcA x0 + 16382) / 16383 - (3 * WcA (fst (deflate_core x0 f)) + 16382) / 16383
        + 3 * (fqx x0 n f - fqx (fst (deflate_core x0 f)) (n - u) f).
Proof.
  intros inp x0 f n u P En Hu E1 SW. set (x1 := fst (deflate_core x0 f)) in *.
  assert (Hfo : defl_forced_core x0 f <= fqx x0 n f /\
                defl_forced_core x0 f <= fqx x0 n f - fqx x1 (n - u) f).
  { destruct (defl_forced_01 x0 f) as [F0|F1].
    - rewrite F0. pose proof (fq_q3 inp x0 f n (n - u) P En ltac:(lia)) as Q3. fold x1 in Q3.
      pose proof (fqx_rng x0 n f). lia.
    - rewrite F1. pose proof (fq_q1 inp x0 f n P En F1) as Q1. rewrite Q1.
      destruct (defl_q2 inp x0 f P F1) as (S0 & L0 & A0 & M0 & FS). fold x1 in S0, L0, A0, M0, FS.
      assert (Z1 : fqx x1 (n - u) f = 0).
      { unfold fqx. destruct (Z.eqb_spec f ZIface.Z_NO_FLUSH); [reflexivity|].
        destruct (Z.eqb_spec f ZIface.Z_FINISH) as [EF|EF].
        - rewrite (FS EF), L0. reflexivity.
        - assert (N0 : n - u = 0) by (rewrite <- E1; exact A0). rewrite N0.
          unfold DAB_Q13.dquiet. rewrite S0, L0. cbn.
          assert (MA : slow_walk x1 = true -> ds_match_available x1 = 0) by (intros W1; rewrite SW in W1; exact (M0 W1)).
          destruct (slow_walk x1); [rewrite (MA eq_refl); reflexivity| destruct (ds_match_available x1 =? 0); reflexivity]. }
      rewrite Z1. lia. }
  destruct (defl_forced_01 x0 f) as [F|F]; rewrite F in Hfo |- *.
  - split.
    + unfold za_wpre. rewrite za_W_split, En. pose proof (wpre_le (WcA x0) n 0 ltac:(lia) ltac:(lia)). lia.
    + unfold za_wpost. rewrite !za_W_split, En, E1.
      replace (WcA x0 + n - (WcA x1 + (n - u))) with (WcA x0 + u - WcA x1) by lia.
      pose proof (wpost_le (WcA x0) (WcA x1) u 0 ltac:(lia) ltac:(lia)). lia.
  - split.
    + unfold za_wpre. rewrite za_W_split, En. pose proof (wpre_le (WcA x0) n 1 ltac:(lia) ltac:(lia)). lia.
    + unfold za_wpost. rewrite !za_W_split, En, E1.
      replace (WcA x0 + n - (WcA x1 + (n - u))) with (WcA x0 + u - WcA x1) by lia.
      pose proof (wpost_le (WcA x0) (WcA x1) u 1 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dparams_forced_01 : forall s l st, dparams_forced s l st = 0 \/ dparams_forced s l st = 1.
Proof.
  intros s l st. unfold dparams_forced.
  destruct (deflateStateCheck s); [left; reflexivity|].
  match goal with |- context [if ?c then 0 else _] => destruct c end; [left; reflexivity|].
  match goal with |- context [if ?c then defl_forced_core _ _ else 0] => destruct c end;
    [apply defl_forced_01| left; reflexivity].
Qed.

Lemma params_credit : forall x0 x1 fo, (fo = 0 \/ fo = 1) -> cs_avail_in (ds_strm x0) = 0 -> cs_avail_in (ds_strm x1) = 0 ->
  za_wpre x0 fo <= (3 * WcA x0 + 16382) / 16383 + 3
  /\ za_wpost x0 x1 fo <= (3 * WcA x0 + 16382) / 16383 - (3 * WcA x1 + 16382) / 16383 + 3.
Proof.
  intros x0 x1 fo Hfo E0 E1. split.
  - unfold za_wpre. rewrite za_W_split, E0. pose proof (wpre_le (WcA x0) 0 fo ltac:(lia) ltac:(lia)). lia.
  - unfold za_wpost. rewrite !za_W_split, E0, E1.
    replace (WcA x0 + 0 - (WcA x1 + 0)) with (WcA x0 + 0 - WcA x1) by lia.
    pose proof (wpost_le (WcA x0) (WcA x1) 0 fo ltac:(lia) ltac:(lia)). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* DREP at the call                                                          *)
(* ------------------------------------------------------------------------- *)

(** The stream's head cells (the gz pre) and zrdA's private cells and DST give compress_fuzzer's DREP of the call state, at
    the layout with the call's input and output pointers. *)
Lemma drep_call : forall (m : mem) S ni no ao p1 p2 As Aw Ap Ah Ab (x : deflate_state) inb,
  rw_cells bsegs m S (zs_head ni (zlength inb) (cs_total_in (ds_strm x)) no ao (cs_total_out (ds_strm x)) p1 p2) ->
  (exists p3 resv, rw_cells bsegs m (S + ZSTREAM_PUB)
                     (zs_priv_cells haI (dlayA_of S As Aw Ap Ah Ab) (cs_msg (ds_strm x)) (cs_data_type (ds_strm x))
                                    (cs_adler (ds_strm x)) p3 resv)) ->
  DST haI bsegs m (dlayA_of S As Aw Ap Ah Ab) x ->
  DREP haI bsegs m (dl_io (dlayA_of S As Aw Ap Ah Ab) ni no)
       (DeflateState.set_strm x (call_strmA (ds_strm x) inb ao)).
Proof.
  intros m S ni no ao p1 p2 As Aw Ap Ah Ab x inb H (p3 & resv & HP) HD. split.
  - exists p1, p2, p3, resv. unfold zs_call_cells. apply Zh_kit.rw_cells_app. split.
    + unfold zs_head in H. cbn. rewrite !Z.add_0_r. unfold zlength in *. rewrite length_map. exact H.
    + cbn. exact HP.
  - apply DST_io. apply DST_set_strmA. exact HD.
Qed.

(** The caller's buffers as compress_fuzzer's din / dout of the call state (input read mod 256; no output yet). *)
Lemma zb8_mod256 : forall l, map (Z_to_bv 8) (map (fun v => v mod 256) l) = map (Z_to_bv 8) l.
Proof.
  intros l. rewrite map_map. apply map_ext. intros v. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  replace (bv_modulus 8) with 256 by reflexivity. apply Z.mod_mod. lia.
Qed.

Lemma din_call : forall (m : mem) L ni no (inb : list Z),
  bytes_at bsegs m ni (gz_bytes inb) -> din bsegs m (dl_io L ni no) (map (fun v => v mod 256) inb).
Proof.
  intros m L ni no inb H. unfold din, gz_bytes in *. cbn.
  match goal with |- context [?f (map (fun v => v mod 256) inb)] =>
    change (f (map (fun v => v mod 256) inb)) with (map (Z_to_bv 8) (map (fun v => v mod 256) inb)) end.
  rewrite zb8_mod256. exact H.
Qed.

Lemma dout_call : forall (m : mem) L ni no (w : list Z) (x : deflate_state) inb ao,
  u8arr bsegs m no (gz_bytes w) ->
  dout bsegs m (dl_io L ni no) (gz_bytes w) (ds_strm (DeflateState.set_strm x (call_strmA (ds_strm x) inb ao))).
Proof. intros m L ni no w x inb ao H. unfold dout. cbn. exact H. Qed.

(** DREP after the call, split back into the gz layer's head cells, zrdA's private cells and DST. *)
Lemma drep_back : forall (m : mem) S ni no As Aw Ap Ah Ab (x : deflate_state),
  DREP haI bsegs m (dl_io (dlayA_of S As Aw Ap Ah Ab) ni no) x ->
  (exists p1 p2, rw_cells bsegs m S (zs_head (ni + cs_next_in (ds_strm x)) (cs_avail_in (ds_strm x)) (cs_total_in (ds_strm x))
                                            (no + Z.of_nat (length (cs_out_rev (ds_strm x)))) (cs_avail_out (ds_strm x))
                                            (cs_total_out (ds_strm x)) p1 p2))
  /\ (exists p3 resv, rw_cells bsegs m (S + ZSTREAM_PUB)
                        (zs_priv_cells haI (dlayA_of S As Aw Ap Ah Ab) (cs_msg (ds_strm x)) (cs_data_type (ds_strm x))
                                       (cs_adler (ds_strm x)) p3 resv))
  /\ DST haI bsegs m (dlayA_of S As Aw Ap Ah Ab) x.
Proof.
  intros m S ni no As Aw Ap Ah Ab x ((p1 & p2 & p3 & resv & HC) & HD).
  unfold zs_call_cells in HC. apply Zh_kit.rw_cells_app in HC. destruct HC as [H1 H2].
  split; [exists p1, p2; unfold zs_head; cbn in H1 |- *; exact H1|].
  split; [exists p3, resv; cbn in H2 |- *; exact H2|].
  exact (DST_io_back m _ x ni no HD).
Qed.

(** The output buffer after the call. *)
Lemma map_skipn_gen : forall (A B : Type) (f : A -> B) n l, map f (skipn n l) = skipn n (map f l).
Proof. intros A B f n. induction n as [|n IH]; intros [|x l]; cbn; try reflexivity. apply IH. Qed.

Lemma dout_back : forall (m : mem) L ni no (w : list Z) (c : cstrm),
  dout bsegs m (dl_io L ni no) (gz_bytes w) c -> u8arr bsegs m no (gz_bytes (lput w 0 (rev (cs_out_rev c)))).
Proof.
  intros m L ni no w c H. unfold dout, Z_drep.outv in H. unfold lput, gz_bytes in *. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add].
  change (firstn 0 w) with (@nil Z). cbn [app]. rewrite map_app, length_rev, map_skipn_gen. exact H.
Qed.

Section DeflA.
Context {St Cl DS IS : Type}.
Variable dx : DS -> deflate_state.
Variable sdx : DS -> deflate_state -> DS.
Variables (ds dw dp dh db : DS -> gptr).
Hypothesis DX_SDX : forall d x, dx (sdx d x) = x.
Hypothesis PTR_SDX : forall d x, ds (sdx d x) = ds d /\ dw (sdx d x) = dw d /\ dp (sdx d x) = dp d
                                 /\ dh (sdx d x) = dh d /\ db (sdx d x) = db d.

Definition gd_deflate_ofA (d : DS) (inb : list Z) (ao flush : Z) : DS * Z * list Z * Z :=
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) inb ao) in
  let '(x1, rc) := deflate_core x0 flush in
  (sdx d x1, cs_next_in (ds_strm x1), rev (cs_out_rev (ds_strm x1)), rc).

Variable gops : gz_ops (@M St) gptr DS IS.
Hypothesis GDEFL : forall d inb ao flush, gd_deflate gops d inb ao flush = gd_deflate_ofA d inb ao flush.

Variable dinv : deflate_state -> Prop.
Local Notation zrdI := (zrdA gaddr dx ds dw dp dh db dinv).
Local Notation dblocksI := (dblocksA ds dw dp dh db).
Definition d_tinA (d : DS) : Z := cs_total_in (ds_strm (dx d)).
Definition d_toutA (d : DS) : Z := cs_total_out (ds_strm (dx d)).

Variable env : Cl -> St -> mem -> list (gptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable cfk_of : gz_callee -> nat.

(** The credit (GzCreditA: C and phi, as section variables until its instance values are settled). *)
Variable C : Z.
Variable phi : DS -> Z.
Definition psiA (d : DS) (n f : Z) : Z := phi d + 3 * fqx (dx d) n f.

(** The machine statement, and the path premise at a call (DPATH: coming conversion of
    GzDA/DA_PathBr.defl_pathg4_intro; stated at DInstance's call state from zrdA's dinv and the call's bounds). *)
Hypothesis DEFL_CPS : deflate_in_cpsG4 RT.
Hypothesis DPATH : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  defl_pathgA4 (zc_input zc) flush (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)
               (DeflateState.set_strm x (cstrm_of_call zc)).

(** The target, at the instance. *)
Definition deflate_cspecA_inst : Prop :=
  deflate_cspecA gops gaddr (fun b => zrdI b) d_tinA d_toutA dblocksI env frame cl_live cl_frames RT nstep
    cpc_of cstack_of cfk_of C psiA.

Hypothesis CPC : cpc_of CDeflate = ZA_DEFLATE.
Hypothesis STK : ZA_DEFL_STACK <= cstack_of CDeflate.
Hypothesis FK : (ZA_FRAMES <= cfk_of CDeflate)%nat.
Hypothesis C1 : 1 <= C.
Hypothesis PHI : forall d, dinv (dx d) -> phi d = (3 * WcA (dx d) + 16382) / 16383.
Local Ltac phi_ok := first [ assumption | rewrite DX_SDX; assumption ].
Hypothesis DZOK : forall x, dinv x -> zstrm_okP (zstrm_of_cs (ds_strm x)).
Hypothesis DFLD : forall x, dinv x ->
  ds_sym_end x = 49149 /\ 0 <= ds_lookahead x /\ 0 <= ds_sym_next x /\ 0 <= ds_match_available x.
Hypothesis DCORE : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  let x1 := fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  let rc := snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) in
  dinv x1 /\ 0 <= cs_next_in (ds_strm x1) <= zlength (zc_input zc)
  /\ cs_next_in (ds_strm x1) + cs_avail_in (ds_strm x1) = zlength (zc_input zc)
  /\ Z.of_nat (length (cs_out_rev (ds_strm x1))) + cs_avail_out (ds_strm x1) = zc_avail_out zc
  /\ 0 <= cs_avail_out (ds_strm x1) /\ - 2 ^ 31 <= rc < 2 ^ 31.
Hypothesis DLSF : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  slow_walk (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))
  = slow_walk (DeflateState.set_strm x (cstrm_of_call zc)).

Definition dlayI (S : Z) (d : DS) :=
  dlayA_of S (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d)).

Hypothesis AF : art_facts RT.
Hypothesis ENV_MI : forall c s m O sp tp lo, env c s m O sp tp lo -> mem_inv bsegs m.
Hypothesis ENV_LIB : forall c s m O sp tp lo, env c s m O sp tp lo -> LIB_A m.

Lemma ENV_DENV : forall (Σ : rts RT) c s m O sp tp lo S ni no d b (w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  dhome gaddr dblocksI O S d -> zrdI b m S d ->
  (length (rt_frames RT Σ) + ZA_FRAMES <= FRAMES_MAX)%nat -> bv_unsigned sp mod 16 = 0 ->
  bv_unsigned sp <= rt_ceil RT Σ ->
  denvA RT Σ m (dl_io (dlayI S d) ni no) (bv_unsigned sp) lo.
Proof.
  intros Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ HFR HAL HCE.
  pose proof HE as (EV & _ & HLV & _).
  pose proof CALL as (STK0 & LO0 & _ & TOP0 & _).
  destruct HOME as (INC & q & n & Hq & NQ & Q1 & Q2 & QA & QN & SA).
  rewrite Forall_forall in HLV.
  assert (LQ : In (gaddr q, n) (rt_live RT Σ)) by exact (HLV (q, n) Hq).
  pose proof (af_live_range RT AF Σ m _ _ ART0 LQ) as (P0 & PE & _).
  pose proof (af_sp0_range RT AF Σ m ART0) as (_ & SP0U).
  assert (LB : forall p k, In (p, k) (dblocksI d) -> In (gaddr p, k) (rt_live RT Σ))
    by (intros p k Hin; exact (HLV (p, k) (INC _ Hin))).
  constructor.
  - exact ART0.
  - exact (ENV_MI c s m O sp tp lo EV).
  - exact STK0.
  - exact LO0.
  - exact TOP0.
  - exact HAL.
  - exact HCE.
  - intros ch Hch. unfold dchunks in Hch.
    destruct Hch as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + apply (LB (db d) 65536). unfold dblocksA. right; right; right; right; left; reflexivity.
    + apply (LB (dh d) 65536). unfold dblocksA. right; right; right; left; reflexivity.
    + apply (LB (dp d) 65536). unfold dblocksA. right; right; left; reflexivity.
    + apply (LB (dw d) 65536). unfold dblocksA. right; left; reflexivity.
    + apply (LB (ds d) 5968). unfold dblocksA. left; reflexivity.
  - right. exists (gaddr q), n. split; [exact LQ|].
    split.
    { intros Hin. apply NQ. unfold dchunks in Hin. unfold dblocksA. cbn [map fst snd].
      destruct Hin as [E|[E|[E|[E|[E|[]]]]]]; rewrite <- E.
      - right; right; right; right; left; reflexivity.
      - right; right; right; left; reflexivity.
      - right; right; left; reflexivity.
      - right; left; reflexivity.
      - left; reflexivity. }
    change (Z_drep.dl_S (dl_io (dlayI S d) ni no)) with S. unfold ZSTREAM_SIZE in Q2.
    split; [lia|]. split; [lia|]. split; [exact QA| exact QN].
  - change (Z_drep.dl_S (dl_io (dlayI S d) ni no)) with S.
    destruct (af_acc_live RT AF Σ m _ _ ART0 LQ) as (_ & ACC).
    unfold STACK_WIN in PE, LO0. unfold ZSTREAM_SIZE in Q2.
    apply zsh_of_acc; [exact SA| lia| unfold USTACK_TOP, UTOP in SP0U; cbn; lia|].
    unfold acc in ACC |- *. intros i Hi. cbn in Hi.
    destruct (ACC (S - gaddr q + i) ltac:(lia)) as (bb & B1 & B2). exists bb.
    replace (S + i) with (gaddr q + (S - gaddr q + i)) by lia. exact (conj B1 B2).
  - exact HFR.
  - exact (ENV_LIB c s m O sp tp lo EV).
Qed.

(** in_placeA's third case at the call's runtime state: the caller's stack buffer is [in_stk] (its acc survives any
    later world with the same shadow and stack base: art_acc_stack_keep). *)
Lemma in_placeA_stk : forall (Σ : rts RT) (m : mem) (sp : word) (ni n : Z),
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= bv_unsigned sp ->
  bv_unsigned sp <= ni -> ni + n <= USTACK_TOP - 10 -> acc bsegs m ni n -> in_stk RT Σ (bv_unsigned sp) ni n.
Proof.
  intros Σ m sp ni n HA HS H1 H2 H3. split; [exact H1|]. split; [exact H2|].
  intros Σ' m' HA' EV ES.
  exact (art_acc_stack_keep RT AF Σ Σ' m m' ni n HA HA' EV ES ltac:(lia) ltac:(lia) H3).
Qed.

Hypothesis IO : forall (Σ : rts RT) c s m O sp tp lo S ni no d (inb w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - cstack_of CDeflate -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  in_placeA gaddr dblocksI O sp S ni d inb m ->
  dlay_below (dl_io (dlayI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (dlayI S d) ni no) (zlength (map (fun v => v mod 256) inb)) (Z.of_nat (length (gz_bytes w))) lo
       (bv_unsigned sp)
  /\ (map (fun v => v mod 256) inb = [] \/ in_chunk (rt_live RT Σ) ni (zlength (map (fun v => v mod 256) inb))
      \/ in_stk RT Σ (bv_unsigned sp) ni (zlength (map (fun v => v mod 256) inb)))
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RT Σ) no (Z.of_nat (length (gz_bytes w)))).

Lemma dcall_wfA : forall x inb ao, dinv x -> 0 <= ao < 2 ^ 31 -> zlength inb < 2 ^ 31 ->
  dcall_wf (dcallA (ds_strm x) inb ao).
Proof.
  intros x inb ao HI Ha Hn. unfold dcall_wf, dcallA; cbn [zc_strm zc_avail_out zc_input].
  split; [exact (DZOK x HI)|]. split; [lia|]. split; [unfold zlength in *; rewrite length_map; lia|].
  unfold bytes_okP. apply Forall_forall. intros v Hv. apply in_map_iff in Hv as (u & <- & _).
  pose proof (Z.mod_pos_bound u 256 ltac:(lia)). lia.
Qed.

Lemma WcA_set : forall x c, WcA (DeflateState.set_strm x c) = WcA x.
Proof. reflexivity. Qed.

Lemma fqx_set : forall x c n f, fqx (DeflateState.set_strm x c) n f = fqx x n f.
Proof. reflexivity. Qed.

(** The entry half: call_contract_Ar's entry facts give DEFL_CPS's premises at the call state [x0] and the
    layout [dl_io (dlayI S d) ni no]. *)
Lemma defl_entry : forall O S ni no flush d b (inb w : list Z) p1 p2
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) c s lo (Σ : rts RT) PMc,
  0 <= flush <= Z_BLOCK -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  dhome gaddr dblocksI O S d ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  rw_cells bsegs m S (zs_head ni (zlen inb) (d_tinA d) no (zlen w) (d_toutA d) p1 p2) ->
  zrdI b m S d -> bytes_at bsegs m ni (gz_bytes inb) -> u8arr bsegs m no (gz_bytes w) ->
  a0 = wz S -> a1 = gzw flush -> in_placeA gaddr dblocksI O sp S ni d inb m ->
  lo <= bv_unsigned sp - cstack_of CDeflate -> bv_unsigned sp mod 16 = 0 -> FP.frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + cfk_of CDeflate <= FRAMES_MAX)%nat ->
  C * zlen inb + psiA d (zlen inb) flush <= rt_credit RT Σ ->
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) inb (zlen w)) in
  let L := dl_io (dlayI S d) ni no in
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L (gz_bytes w) lo (bv_unsigned sp))
            (za_wpost x0 (fst (deflate_core x0 flush)) (defl_forced_core x0 flush)) m
            (fun v m' => v = wz (snd (deflate_core x0 flush) mod 2^64)
                         /\ DREP haI bsegs m' L (fst (deflate_core x0 flush))
                         /\ dout bsegs m' L (gz_bytes w) (ds_strm (fst (deflate_core x0 flush))))).
Proof.
  intros O S ni no flush d b inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Σ PMc Hfl Hw Hinb Hov OWN HOME DJN HE HH HZ HB HU E0 E1 HIP Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM
    HCR x0 L.
  pose proof HE as (_ & HTP & _).
  destruct (IO Σ c s m O sp tp lo S ni no d inb w HE ART0 CALL Hlo Hw Hinb Hov OWN DJN HIP) as (BEL & SEP & IC & OC).
  assert (DENV : denvA RT Σ m L (bv_unsigned sp) lo).
  { apply (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ); [lia| exact Hal| exact HCEIL]. }
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'. destruct HZ' as ((PR & DSTd & DI) & _).
  assert (Hn : zlength (map (fun v => v mod 256) inb) = zlen inb) by (unfold zlength, zlen; rewrite length_map; reflexivity).
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (DW : dcall_wf (dcallA (ds_strm (dx d)) inb (zlen w))) by (apply dcall_wfA; [exact DI| lia| unfold zlength; exact Hinb]).
  assert (DP : defl_pathgA4 (map (fun v => v mod 256) inb) flush (deflate_core x0 flush) x0)
    by exact (DPATH (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb)
                    ltac:(unfold dcallA; cbn [zc_avail_out]; lia)).
  destruct (DCORE (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb)
              ltac:(unfold dcallA; cbn [zc_avail_out]; lia)) as (DI1 & NI1 & NA1 & OL1 & AO1 & RC1).
  change (zc_input (dcallA (ds_strm (dx d)) inb (zlen w))) with (map (fun v => v mod 256) inb) in NI1, NA1.
  change (zc_avail_out (dcallA (ds_strm (dx d)) inb (zlen w))) with (zlen w) in OL1.
  rewrite Hn in NI1, NA1.
  change (DeflateState.set_strm (dx d) (cstrm_of_call (dcallA (ds_strm (dx d)) inb (zlen w)))) with x0 in *.
  pose proof (DLSF (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl
                ltac:(unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb) ltac:(unfold dcallA; cbn [zc_avail_out]; lia)) as LSF.
  change (DeflateState.set_strm (dx d) (cstrm_of_call (dcallA (ds_strm (dx d)) inb (zlen w)))) with x0 in LSF.
  destruct (call_credit (map (fun v => v mod 256) inb) x0 flush (zlen inb) (cs_next_in (ds_strm (fst (deflate_core x0 flush))))
              DP ltac:(cbn; exact Hn) ltac:(lia) ltac:(lia) LSF) as [CR1 _].
  destruct (DFLD (dx d) DI) as (SE & LA & SN & MA).
  apply (DEFL_CPS Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m
           L x0 flush (map (fun v => v mod 256) inb) (gz_bytes w) lo).
  - exact FDO.
  - exact MST.
  - exact E0.
  - rewrite E1. unfold gzw. rewrite Z.mod_small; [reflexivity|].
    destruct Hfl as [H0 H1]. split; [exact H0|]. eapply Z.le_lt_trans; [exact H1| reflexivity].
  - exact HTP.
  - exact (drep_call m S ni no (zlen w) p1 p2 (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d))
             (dx d) inb ltac:(unfold d_tinA, d_toutA in HH; unfold zlength; exact HH) PR DSTd).
  - exact (din_call m (dlayI S d) ni no inb HB).
  - exact (dout_call m (dlayI S d) ni no w (dx d) inb (zlen w) HU).
  - exact DENV.
  - lia.
  - unfold ZA_DEFL_COSTG. unfold psiA in HCR. rewrite PHI in HCR by phi_ok. rewrite WcA_set in CR1. rewrite fqx_set in CR1.
    assert (0 <= zlen inb) by (unfold zlen; lia). nia.
  - exact BEL.
  - rewrite Hwl in SEP |- *. exact SEP.
  - exact IC.
  - exact OC.
  - exact Hfl.
  - exact SE.
  - exact LA.
  - exact SN.
  - exact MA.
  - exact DP.
  - (* io_in: the call's avail_in is the input's length *)
    intros HA0.
    first [ assert (Ex : cs_avail_in (ds_strm x0) = zlength (map (fun v => v mod 256) inb)) by reflexivity
          | assert (Ex : cs_avail_in (ds_strm x0) = zlength inb) by reflexivity ].
    unfold zlength, zlen in *. rewrite ?length_map in *. lia.
  - apply Nat2Z.inj_le. rewrite Hwl. lia.
Qed.

(** The exit half's laws.
    - DLIVE .. DBUF: the model's facts about the return code and the stream flag at [dinv] (the instance: GzW/DSpecsI's
      dinvq_live, dinvq_fin_all_in, dinvq_rc4 with dinvq_no_se, dinvq_all_in, dinvq_buf_error).
    - LAW_KEEP: GzContractsB's [law_A_keep] at the instance.
    - W_CLIENT: a client byte outside the owned blocks is outside deflate's write set (the free stack is not client
      memory; the stream, the five blocks and the output buffer are owned).
    - KX_KEEP: the caller's kept intervals ([kx_off], apart from the stream, the output and the blocks) are client
      bytes outside the write set, so the runtime keeps them. *)
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis DLIVE : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> ds_status x <> FINISH_STATE -> flush <> Z_FINISH ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) <> FINISH_STATE.
Hypothesis DFIN : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  ds_status (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)) = FINISH_STATE ->
  (ds_status x <> FINISH_STATE \/ zc_input zc = []) ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis DRC : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 -> (ds_status x <> FINISH_STATE \/ flush = Z_FINISH) ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END
  \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR.
Hypothesis DALL : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 ->
  zc_avail_out zc < 2 ^ 31 ->
  (snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_OK
   \/ snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_STREAM_END) ->
  Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)))))
    < zc_avail_out zc ->
  cs_next_in (ds_strm (fst (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush))) = zlength (zc_input zc).
Hypothesis DBUF : forall x zc flush, dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK ->
  zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  snd (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) = Z_BUF_ERROR -> ds_status x <> FINISH_STATE ->
  0 < zc_avail_out zc -> zc_input zc = [].
Hypothesis LAW_KEEP : law_A_keep gaddr env frame cl_live cl_frames RT.
(** W_CLIENT, proved from the runtime's facts: a client byte (at the runtime's view) outside the owned blocks is
    outside deflate's write set.  The free stack [lo, sp) holds no client byte (the image's statics lie below the
    stack; every live chunk, fake frame and frame shadow ends below [rt_sp0 - STACK_WIN <= lo]); the stream, the
    five blocks and the output buffer are owned. *)

Lemma outside_notin : forall W a l h, outside W a -> In (l, h) W -> ~ (l <= a < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros a l h Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Hin as [E|Hin].
  - inversion E; subst. intros Hr. destruct Ho as [Hx _]. lia.
  - destruct Ho as [_ Ho]. exact (IH a l h Ho Hin).
Qed.

Lemma outside_intro : forall W a, (forall l h, In (l, h) W -> ~ (l <= a < h)) -> outside W a.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn; [exact I|].
  split; [pose proof (H l0 h0 (or_introl eq_refl)); lia| apply IH; intros l h Hin; exact (H l h (or_intror Hin))].
Qed.

Lemma w_client : forall (Σ : rts RT) (m : mem) O sp lo S ni no d (w : list Z),
  ART RT Σ m -> call_ok RT Σ m sp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
  outside (fp_of gaddr O) (bv_unsigned a) ->
  outside (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) (bv_unsigned a).
Proof.
  intros Σ m O sp lo S ni no d w ART0 CALL OWN a HA Ho.
  pose proof CALL as (_ & LO0 & _ & _ & _).
  pose proof (af_sp0_win RT AF Σ m ART0) as W0.
  assert (NS : ~ (lo <= bv_unsigned a < bv_unsigned sp)).
  { intros Hr. unfold STACK_WIN in LO0.
    destruct HA as [H|[H|[H|[H|H]]]].
    - lia.
    - pose proof (client_static_range _ H). lia.
    - destruct H as (p & n & Hin & Ha). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). lia.
    - destruct H as (f & k & Hin & Ha). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (F0 & E & _).
      unfold STACK_WIN in E. pose proof (fs_size_pos k). unfold shad, SHB in Ha. pose proof (Z.div_le_mono (f + fs_size k) (rt_sp0 RT Σ - 8388608) 8 ltac:(lia) E) as D1.
      pose proof (Z.mul_div_le (rt_sp0 RT Σ - 8388608) 8 ltac:(lia)) as D2. lia. }
  unfold owned_in in OWN. rewrite Forall_forall in OWN.
  assert (OWS : forall l h, In (l, h) ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
                  ~ (l <= bv_unsigned a < h)).
  { intros l h Hin Hr. destruct (OWN (l, h) Hin) as (lo' & hi' & Hin' & L1 & H1).
    apply (outside_notin _ _ _ _ Ho Hin'). cbn [fst snd] in *. lia. }
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  apply outside_intro. intros l h Hin.
  unfold slow_W in Hin. cbn [In] in Hin.
  destruct Hin as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst l h; clear E.
  - exact NS.
  - intros Hr. apply (OWS S (S + ZSTREAM_SIZE) (or_introl eq_refl)). cbn in Hr. unfold ZSTREAM_SIZE. lia.
  - intros Hr. apply (OWS (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI S d) ni no)) with (gaddr (ds d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dw d)) (gaddr (dw d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; left; reflexivity. }
    change (Z_drep.dl_Aw (dl_io (dlayI S d) ni no)) with (gaddr (dw d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dp d)) (gaddr (dp d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ap (dl_io (dlayI S d) ni no)) with (gaddr (dp d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI S d) ni no)) with (gaddr (dh d)) in Hr. lia.
  - intros Hr. apply (OWS (gaddr (db d)) (gaddr (db d) + 65536)).
    { unfold fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ab (dl_io (dlayI S d) ni no)) with (gaddr (db d)) in Hr. lia.
  - intros Hr. apply (OWS no (no + zlen w) (or_intror (or_introl eq_refl))).
    change (Z_drep.dl_NO (dl_io (dlayI S d) ni no)) with no in Hr. rewrite Hwl in Hr. lia.
Qed.
(** KX_KEEP, proved: a byte of a kept interval is client memory (an owned block's, which is a live chunk, or the
    caller's stack at or above sp) outside deflate's write set (below lo or at or above sp, and apart from the
    stream, the output and the blocks by disj_all); above the user stack top nothing is mapped. *)
Lemma disjoint_from_notin : forall W b n l h x, disjoint_from W b n -> In (l, h) W -> b <= x < b + n -> ~ (l <= x < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros b n l h x D Hin Hx; [destruct Hin|].
  cbn in D. destruct D as [D0 D]. destruct Hin as [E|Hin].
  - inversion E; subst. lia.
  - exact (IH b n l h x D Hin Hx).
Qed.

Lemma notout_in : forall W a, ~ outside W a -> exists l h, In (l, h) W /\ l <= a < h.
Proof.
  induction W as [|[l0 h0] W IH]; intros a H; cbn in H; [exfalso; apply H; exact I|].
  destruct (Z_lt_le_dec a l0) as [A|A]; [| destruct (Z_lt_le_dec a h0) as [B|B]].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
  - exists l0, h0. split; [left; reflexivity| lia].
  - destruct (IH a) as (l & h & Hin & Hr); [intros Ho; apply H; split; [lia| exact Ho]|].
    exists l, h. split; [right; exact Hin| exact Hr].
Qed.

Lemma kx_keep : forall (Σ : rts RT) c s (m m' : mem) O sp tp lo S ni no d (w : list Z) Kx,
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  mem_inv bsegs m -> mem_inv bsegs m' ->
  disj_all ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp gaddr dblocksI S d) Kx -> kx_off gaddr O sp Kx ->
  wmono bsegs m m' ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
             (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) m m' ->
  keeps bsegs Kx m m'.
Proof.
  intros Σ c s m m' O sp tp lo S ni no d w Kx HE ART0 CALL MI MI' DJ KX WM PRES x Hx.
  split; [| apply WM].
  pose proof HE as (_ & _ & HLV & _).
  pose proof CALL as (_ & LO0 & _ & _ & _).
  destruct (notout_in Kx (bv_unsigned x) Hx) as (l & h & Hin & Hr).
  unfold disj_all in DJ. rewrite Forall_forall in DJ. pose proof (DJ (l, h) Hin) as DJi. cbn [fst snd] in DJi.
  unfold kx_off in KX. rewrite Forall_forall in KX. pose proof (KX (l, h) Hin) as KXi. cbn [fst snd] in KXi.
  destruct (Z_lt_le_dec (bv_unsigned x) USTACK_TOP) as [Hu|Hu].
  2: { rewrite (mem_inv_none_above m' x MI' Hu), (mem_inv_none_above m x MI Hu). reflexivity. }
  assert (CL : aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned x)
               /\ (bv_unsigned x < lo \/ bv_unsigned sp <= bv_unsigned x)).
  { destruct KXi as [OWi|SPi]; [| split; [left; lia| right; lia]].
    unfold owned_in in OWi. rewrite Forall_forall in OWi.
    destruct (OWi (l, h) (or_introl eq_refl)) as (lo' & hi' & Hin' & L1 & H1). cbn [fst snd] in L1, H1.
    unfold fp_of in Hin'. apply in_map_iff in Hin' as ([p n] & E & Hpn). cbn [fst snd] in E. inversion E; subst lo' hi'.
    clear E. rewrite Forall_forall in HLV. pose proof (HLV (p, n) Hpn) as L2. cbn [fst snd] in L2.
    pose proof (af_live_range RT AF Σ m _ _ ART0 L2) as (_ & E2 & _). unfold STACK_WIN in E2, LO0.
    split; [right; right; left; exists (gaddr p), n; split; [exact L2| lia]| left; lia]. }
  destruct CL as [CL NS].
  apply PRES; [exact CL|].
  assert (W1 : forall l' h', In (l', h') ((S, S + ZSTREAM_PUB) :: (no, no + zlen w) :: dstate_fp gaddr dblocksI S d) ->
                 ~ (l' <= bv_unsigned x < h')).
  { intros l' h' Hin'. exact (disjoint_from_notin _ l (h - l) l' h' (bv_unsigned x) DJi Hin' ltac:(lia)). }
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  apply outside_intro. intros l' h' Hin'.
  unfold slow_W in Hin'. cbn [In] in Hin'.
  destruct Hin' as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; inversion E; subst l' h'; clear E.
  - lia.
  - intros Hr'. cbn in Hr'. destruct (Z_lt_le_dec (bv_unsigned x) (S + ZSTREAM_PUB)) as [A|A].
    + apply (W1 S (S + ZSTREAM_PUB) (or_introl eq_refl)). lia.
    + apply (W1 (S + ZSTREAM_PUB) (S + ZSTREAM_SIZE)); [unfold dstate_fp; right; right; left; reflexivity|].
      unfold ZSTREAM_PUB, ZSTREAM_SIZE in *. lia.
  - intros Hr'. apply (W1 (gaddr (ds d)) (gaddr (ds d) + 5968)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; left; reflexivity. }
    change (Z_drep.dl_As (dl_io (dlayI S d) ni no)) with (gaddr (ds d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dw d)) (gaddr (dw d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Aw (dl_io (dlayI S d) ni no)) with (gaddr (dw d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dp d)) (gaddr (dp d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ap (dl_io (dlayI S d) ni no)) with (gaddr (dp d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (dh d)) (gaddr (dh d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ah (dl_io (dlayI S d) ni no)) with (gaddr (dh d)) in Hr'. lia.
  - intros Hr'. apply (W1 (gaddr (db d)) (gaddr (db d) + 65536)).
    { unfold dstate_fp, fp_of, dblocksA. cbn [map fst snd In]. right; right; right; right; right; right; right; left; reflexivity. }
    change (Z_drep.dl_Ab (dl_io (dlayI S d) ni no)) with (gaddr (db d)) in Hr'. lia.
  - intros Hr'. apply (W1 no (no + zlen w) (or_intror (or_introl eq_refl))).
    change (Z_drep.dl_NO (dl_io (dlayI S d) ni no)) with no in Hr'. rewrite Hwl in Hr'. lia.
Qed.

Theorem gA_deflate_cspecA : deflate_cspecA_inst.
Proof.
  unfold deflate_cspecA_inst, deflate_cspecA, call_contract_Ar.
  intros O S ni no flush d b inb w p1 p2 Kx Hfl Hb Hw Hinb Hov DJ OWN HOME DJN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf
    HE PRE BS Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM HCR HLV HA.
  rewrite GDEFL, GRET. rewrite CPC in HA.
  destruct PRE as (HH & HZ & HB & HU & E0 & E1 & HIP & HKX).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof (defl_entry O S ni no flush d b inb w p1 p2 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ (pin PMc (cfg_model cf)) Hfl Hw Hinb Hov OWN HOME DJN HE HH HZ HB HU
                E0 E1 HIP Hlo Hal HF0 (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) ART0 CALL HCEIL HFRM HCR) as ENT.
  cbv zeta in ENT.
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'. destruct HZ' as ((_ & _ & DI) & HBF).
  assert (Hn : zlength (map (fun v => v mod 256) inb) = zlen inb) by (unfold zlength, zlen; rewrite length_map; reflexivity).
  assert (DW : dcall_wf (dcallA (ds_strm (dx d)) inb (zlen w))) by (apply dcall_wfA; [exact DI| lia| unfold zlength; exact Hinb]).
  assert (Bi : zlength (zc_input (dcallA (ds_strm (dx d)) inb (zlen w))) < 2 ^ 31)
    by (unfold dcallA; cbn [zc_input]; rewrite Hn; exact Hinb).
  assert (Bo : zc_avail_out (dcallA (ds_strm (dx d)) inb (zlen w)) < 2 ^ 31) by (unfold dcallA; cbn [zc_avail_out]; lia).
  pose proof (DPATH (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as DP.
  destruct (DCORE (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as (DI1 & NI1 & NA1 & OL1 & AO1 & RC1).
  pose proof (DLSF (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as LSF.
  pose proof (DLIVE (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as XLIVE.
  pose proof (DFIN (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as XFIN.
  pose proof (DRC (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as XRC.
  pose proof (DALL (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as XALL.
  pose proof (DBUF (dx d) (dcallA (ds_strm (dx d)) inb (zlen w)) flush DI DW Hfl Bi Bo) as XBUF.
  change (zc_input (dcallA (ds_strm (dx d)) inb (zlen w))) with (map (fun v => v mod 256) inb) in *.
  change (zc_avail_out (dcallA (ds_strm (dx d)) inb (zlen w))) with (zlen w) in *.
  rewrite Hn in NI1, NA1, XFIN, XALL.
  set (x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) inb (zlen w))) in *.
  change (DeflateState.set_strm (dx d) (cstrm_of_call (dcallA (ds_strm (dx d)) inb (zlen w)))) with x0 in *.
  destruct (call_credit (map (fun v => v mod 256) inb) x0 flush (zlen inb) (cs_next_in (ds_strm (fst (deflate_core x0 flush))))
              DP ltac:(cbn; exact Hn) ltac:(lia) ltac:(lia) LSF) as [_ CR2].
  rewrite WcA_set, fqx_set in CR2.
  unfold gd_deflate_ofA. fold x0.
  destruct (deflate_core x0 flush) as [x1 rc] eqn:Ecore. cbn [fst snd] in *.
  eapply implMA_ret_cps with (P' := dpostA RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
      (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) (za_wpost x0 x1 (defl_forced_core x0 flush)) m
      (fun v m' => v = wz (rc mod 2^64) /\ DREP haI bsegs m' (dl_io (dlayI S d) ni no) x1
                   /\ dout bsegs m' (dl_io (dlayI S d) ni no) (gz_bytes w) (ds_strm x1))).
  - eapply cps_conseq; [exact ENT| intros c0 E; subst c0; exact HAp| intros c' H; exact H].
  - intros c' (Σ' & HP' & ZS).
    split; [exact (proj2 (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HP'))|].
    destruct ZS as (ZL & ZF & ZP & ZV & ZC).
    exists Σ'. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (v & m' & HR & (ART' & MI' & WM & ST') & PRES & (EV & DR & DO)).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. exact (PRES a H1 (w_client Σ m O sp lo S ni no d w ART0 CALL OWN a H1 Ho)). }
      destruct (LAW_KEEP Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      pose proof HE as (_ & HTP & HLV0 & HCL & HCF & HBD).
      destruct (drep_back m' S ni no _ _ _ _ _ x1 DR) as (DH1 & DP1 & DS1).
      destruct (PTR_SDX d x1) as (P1 & P2 & P3 & P4 & P5).
      split; [| exact (conj ART' (conj MI' ST'))].
      unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Fcsr0.fc_ok fc')|].
      split; [split; [exact Henv'| rewrite ZL, ZF; exact (conj HTP (conj HLV0 (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split; [exact (kx_keep Σ c s m m' O sp tp lo S ni no d w Kx HE ART0 CALL (de_mi _ _ _ _ _ _ (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ ltac:(lia) Hal HCEIL)) MI' DJ HKX WM PRES)|].
      cbv beta iota.
      split; [unfold gzw; exact EV|]. split; [unfold in_int; exact RC1|]. split; [exact NI1|].
      split; [unfold zlen in *; rewrite length_rev; lia|].
      split; [unfold dblocksA; rewrite P1, P2, P3, P4, P5; reflexivity|].
      split.
      { destruct DH1 as (q1 & q2 & HQ). exists q1, q2. unfold d_tinA, d_toutA. rewrite DX_SDX.
        replace (zlen inb - cs_next_in (ds_strm x1)) with (cs_avail_in (ds_strm x1)) by lia.
        replace (no + zlen (rev (cs_out_rev (ds_strm x1)))) with (no + Z.of_nat (length (cs_out_rev (ds_strm x1))))
          by (unfold zlen; rewrite length_rev; reflexivity).
        replace (zlen w - zlen (rev (cs_out_rev (ds_strm x1)))) with (cs_avail_out (ds_strm x1))
          by (unfold zlen in *; rewrite length_rev; lia).
        exact HQ. }
      split; [exact (dout_back m' _ ni no w (ds_strm x1) DO)|].
      exists (negb (ds_status x1 =? FINISH_STATE)).
      split.
      { unfold zrdA, zrdfA_of, zrdA_of. rewrite DX_SDX, P1, P2, P3, P4, P5. cbv zeta.
        split; [split; [exact DP1| split; [exact DS1| exact DI1]]|].
        intros Hb'. apply negb_true_iff in Hb'. apply Z.eqb_neq in Hb'. exact Hb'. }
      split.
      { intros Hf Hbt. apply negb_true_iff. apply Z.eqb_neq. exact (XLIVE (HBF Hbt) Hf). }
      split.
      { intros Hb' Hc. apply negb_false_iff in Hb'. apply Z.eqb_eq in Hb'. apply (XFIN Hb').
        destruct Hc as [Hc|Hc]; [left; exact (HBF Hc)| right; rewrite Hc; reflexivity]. }
      split.
      { apply XRC. destruct Hb as [Hb|Hb]; [left; exact (HBF Hb)| right; exact Hb]. }
      split.
      { intros Hok Hlt. apply (XALL Hok). unfold zlen in Hlt. rewrite length_rev in Hlt. exact Hlt. }
      { intros Hbe Hbt. pose proof (XBUF Hbe (HBF Hbt) ltac:(lia)) as Hnil.
        destruct inb; [reflexivity| discriminate Hnil]. }
    + cbv beta iota. split; [exact ZF|]. split.
      { unfold psiA. rewrite !PHI by phi_ok. rewrite DX_SDX. unfold psiA in HCR. rewrite PHI in HCR by phi_ok.
        assert (C * cs_next_in (ds_strm x1) >= cs_next_in (ds_strm x1)) by nia.
        replace (zlen inb - (zlen inb - cs_next_in (ds_strm x1))) with (cs_next_in (ds_strm x1)) in * by lia.
        nia. }
      split; [exact ZP|]. split; [exact ZV|]. split; [rewrite ZL; lia|].
      rewrite ZL. exact (live_keep_refl _ _ _).
Qed.

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)

(** gd_params at the instance: deflateParams_core on the same call stream with no input (GzDP.DP_Bridge's
    [gd_params_of]). *)
Definition gd_params_ofA (d : DS) (ao level strategy : Z) : DS * list Z * Z :=
  let x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] ao) in
  let '(x1, rc) := deflateParams_core x0 level strategy in
  (sdx d x1, rev (cs_out_rev (ds_strm x1)), rc).

Variable KP : Z.
Hypothesis GPARAMS : forall d ao level strategy, gd_params gops d ao level strategy = gd_params_ofA d ao level strategy.
Hypothesis DPARAMS_CPS : deflateParams_cpsA RT.
Hypothesis CPCP : cpc_of CDeflateParams = ZA_DEFLATEPARAMS.
Hypothesis STKP : ZA_DPARAMS_STACK <= cstack_of CDeflateParams.
Hypothesis FKP : (ZA_FRAMES <= cfk_of CDeflateParams)%nat.
Hypothesis KP3 : 3 <= KP.
Hypothesis C_EQ1 : C = 1.
(** the model's facts at deflateParams (GzDP.DP_Bridge's DP_PATH / DP_DINV / DP_STRM / DP_LIVE, at the ASan path) *)
Hypothesis DP_PATHA : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dparams_pathA4 [] level strategy
    (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)
    (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)).
Hypothesis DP_DINV : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  dinv (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)).
Hypothesis DP_STRM : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  cs_next_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ cs_avail_in (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))) = 0
  /\ (length (cs_out_rev (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                           level strategy)))) <= Z.to_nat ao)%nat
  /\ cs_avail_out (ds_strm (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy)))
     = ao - Z.of_nat (length (cs_out_rev (ds_strm (fst (deflateParams_core
                                                          (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao))
                                                          level strategy)))))
  /\ - 2 ^ 31 <= snd (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy) < 2 ^ 31.
Hypothesis DP_LIVE : forall x level strategy ao, dinv x -> in_int level -> in_int strategy -> 0 <= ao < 2 ^ 31 ->
  ds_status x <> FINISH_STATE ->
  ds_status (fst (deflateParams_core (DeflateState.set_strm x (call_strmA (ds_strm x) [] ao)) level strategy))
  <> FINISH_STATE.
(** IO at deflateParams: no input, but DEFL_CPS's dio_sep still asks the stale next_in to lie below lo or at or
    above sp (io_low). *)
Hypothesis IOP : forall (Σ : rts RT) c s m O sp tp lo S ni no d (w : list Z),
  env_A gaddr env cl_live cl_frames RT Σ c s m O sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo <= bv_unsigned sp - cstack_of CDeflateParams -> 0 <= zlen w < 2 ^ 31 ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (dblocksI d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (dblocksI d)) no (zlen w) ->
  dlay_below (dl_io (dlayI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (dlayI S d) ni no) 0 (Z.of_nat (length (gz_bytes w))) lo (bv_unsigned sp)
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RT Σ) no (Z.of_nat (length (gz_bytes w)))).

Theorem gA_dparams_cspecA : dparams_cspecA gops gaddr (fun b => zrdI b) d_tinA d_toutA dblocksI env frame cl_live
  cl_frames RT nstep cpc_of cstack_of cfk_of C phi KP.
Proof.
  unfold dparams_cspecA, call_contract_Ar.
  intros O S ni no level strategy d b w p1 p2 Kx Hlv Hst Hni Hw DJ OWN HOME DJN.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ PMc cf
    HE PRE BS Hlo Hal HF0 FDO MST ART0 CALL HCEIL HFRM HCR HLV HA.
  rewrite GPARAMS, GRET. rewrite CPCP in HA.
  destruct PRE as (HH & HZ & HU & E0 & E1 & E2 & HKX).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof HE as (_ & HTP & _).
  destruct (IOP Σ c s m O sp tp lo S ni no d w HE ART0 CALL Hlo Hw OWN DJN) as (BEL & SEP & OC).
  assert (DENV : denvA RT Σ m (dl_io (dlayI S d) ni no) (bv_unsigned sp) lo).
  { apply (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ); [lia| exact Hal| exact HCEIL]. }
  pose proof HZ as HZ'. unfold zrdA, zrdfA_of, zrdA_of in HZ'. cbv zeta in HZ'. destruct HZ' as ((PR & DSTd & DI) & HBF).
  assert (Hwl : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  pose proof (DP_PATHA (dx d) level strategy (zlen w) DI Hlv Hst Hw) as DP.
  pose proof (DP_DINV (dx d) level strategy (zlen w) DI Hlv Hst Hw) as DI1.
  destruct (DP_STRM (dx d) level strategy (zlen w) DI Hlv Hst Hw) as (NI1 & NA1 & OL1 & AO1 & RC1).
  pose proof (DP_LIVE (dx d) level strategy (zlen w) DI Hlv Hst Hw) as XLIVE.
  assert (Hdrep : DREP haI bsegs m (dl_io (dlayI S d) ni no)
                    (DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] (zlen w))))
    by exact (drep_call m S ni no (zlen w) p1 p2 (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d))
                (dx d) [] ltac:(unfold d_tinA, d_toutA in HH; exact HH) PR DSTd).
  assert (Hdin : din bsegs m (dl_io (dlayI S d) ni no) []).
  { pose proof Hni as (Hni0 & Hni1).
    unfold din. cbn in Hni0, Hni1 |- *.
    split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. }
  set (x0 := DeflateState.set_strm (dx d) (call_strmA (ds_strm (dx d)) [] (zlen w))) in *.
  assert (A0 : cs_avail_in (ds_strm x0) = 0) by reflexivity.
  destruct (DFLD (dx d) DI) as (SE & LA & SN & MA).
  destruct (params_credit x0 (fst (deflateParams_core x0 level strategy)) (dparams_forced x0 level strategy)
              (dparams_forced_01 x0 level strategy) A0 NA1) as [CR1 CR2].
  rewrite WcA_set in CR1, CR2.
  assert (Hlvw : a1 = wz level) by (rewrite E1; exact (KitB.gzw_wz level)).
  assert (Hstw : a2 = wz strategy) by (rewrite E2; exact (KitB.gzw_wz strategy)).
  unfold gd_params_ofA. fold x0.
  destruct (deflateParams_core x0 level strategy) as [x1 rc] eqn:Ecore. cbn [fst snd] in *.
  eapply implMA_ret_cps with (P' := dpostA RT Σ (pin PMc (cfg_model cf)) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
      (slow_W (dl_io (dlayI S d) ni no) (gz_bytes w) lo (bv_unsigned sp)) (za_wpost x0 x1 (dparams_forced x0 level strategy)) m
      (fun v m' => v = wz (rc mod 2^64) /\ DREP haI bsegs m' (dl_io (dlayI S d) ni no) x1
                   /\ dout bsegs m' (dl_io (dlayI S d) ni no) (gz_bytes w) (ds_strm x1))).
  - eapply cps_conseq; [| intros c0 E; subst c0; exact HAp| intros c' H; exact H].
    pose proof (DPARAMS_CPS Σ (pin PMc (cfg_model cf)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                  s9 s10 s11 t3 t4 t5 t6 F (Fcsr0.mkFc fc HF0) m (dl_io (dlayI S d) ni no) x0 level strategy [] (gz_bytes w) lo)
      as K.
    rewrite Ecore in K. cbn [fst snd] in K. apply K.
    + exact (pin_fdfs_only PMc _ FDO).
    + exact (pin_mat_stable PMc _ MST).
    + exact E0.
    + exact Hlvw.
    + exact Hstw.
    + exact HTP.
    + exact Hdrep.
    + exact Hdin.
    + exact (dout_call m (dlayI S d) ni no w (dx d) [] (zlen w) HU).
    + exact DENV.
    + lia.
    + unfold ZA_DPARAMS_COSTG. rewrite C_EQ1 in HCR. rewrite PHI in HCR by phi_ok. lia.
    + exact BEL.
    + exact SEP.
    + left; reflexivity.
    + exact OC.
    + exact SE.
    + exact LA.
    + rewrite A0. lia.
    + exact SN.
    + exact MA.
    + exact DP.
    + (* io_in: no input pending at deflateParams *)
      intros HA0. exfalso. exact (HA0 A0).
    + unfold gz_bytes. rewrite length_map. unfold zlen in OL1. rewrite Nat2Z.id in OL1. exact OL1.
  - intros c' (Σ' & HP' & ZS).
    split; [exact (proj2 (asta_unpin RT Σ' PMc (cfg_model cf) _ c' HP'))|].
    destruct ZS as (ZL & ZF & ZP & ZV & ZC).
    exists Σ'. split.
    + eapply asta_true. eapply asta_mono; [exact HP'|].
      intros ms (v & m' & HR & (ART' & MI' & WM & ST') & PRES & (EV & DR & DO)).
      destruct HR as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
      assert (KEEP : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of gaddr O) (bv_unsigned a) -> m' a = m a).
      { intros a H1 _ Ho. exact (PRES a H1 (w_client Σ m O sp lo S ni no d w ART0 CALL OWN a H1 Ho)). }
      destruct (LAW_KEEP Σ Σ c s m O sp tp lo s m m' O sp HE ART0 (Z.le_refl _) HE ART0 KEEP WM MI' ST')
        as [Henv' Hfr'].
      pose proof HE as (_ & HTP' & HLV0 & HCL & HCF & HBD).
      destruct (drep_back m' S ni no _ _ _ _ _ x1 DR) as (DH1 & DP1 & DS1).
      destruct (PTR_SDX d x1) as (P1 & P2 & P3 & P4 & P5).
      split; [| exact (conj ART' (conj MI' ST'))].
      unfold gz_post. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', (Fcsr0.fcv fc'), m'.
      split; [reflexivity|]. split; [exact (Fcsr0.fc_ok fc')|].
      split; [split; [exact Henv'| rewrite ZL, ZF; exact (conj HTP' (conj HLV0 (conj HCL (conj HCF HBD))))]|].
      split; [exact Hfr'|].
      split; [exact (kx_keep Σ c s m m' O sp tp lo S ni no d w Kx HE ART0 CALL (de_mi _ _ _ _ _ _ (ENV_DENV Σ c s m O sp tp lo S ni no d b w HE ART0 CALL OWN HOME HZ ltac:(lia) Hal HCEIL)) MI' DJ HKX WM PRES)|].
      cbv beta iota.
      split; [unfold gzw; exact EV|]. split; [unfold in_int; exact RC1|].
      split; [unfold zlen in *; rewrite length_rev; rewrite Nat2Z.id in OL1; lia|].
      split; [unfold dblocksA; rewrite P1, P2, P3, P4, P5; reflexivity|].
      split.
      { destruct DH1 as (q1 & q2 & HQ). exists q1, q2. unfold d_tinA, d_toutA. rewrite DX_SDX.
        rewrite NI1, NA1, Z.add_0_r in HQ. rewrite AO1 in HQ.
        replace (no + zlen (rev (cs_out_rev (ds_strm x1)))) with (no + Z.of_nat (length (cs_out_rev (ds_strm x1))))
          by (unfold zlen; rewrite length_rev; reflexivity).
        replace (zlen w - zlen (rev (cs_out_rev (ds_strm x1)))) with (zlen w - Z.of_nat (length (cs_out_rev (ds_strm x1))))
          by (unfold zlen; rewrite length_rev; reflexivity).
        exact HQ. }
      split; [exact (dout_back m' _ ni no w (ds_strm x1) DO)|].
      exists (negb (ds_status x1 =? FINISH_STATE)).
      split.
      { unfold zrdA, zrdfA_of, zrdA_of. rewrite DX_SDX, P1, P2, P3, P4, P5. cbv zeta.
        split; [split; [exact DP1| split; [exact DS1| exact DI1]]|].
        intros Hb'. apply negb_true_iff in Hb'. apply Z.eqb_neq in Hb'. exact Hb'. }
      { intros Hbt. apply negb_true_iff. apply Z.eqb_neq. exact (XLIVE (HBF Hbt)). }
    + cbv beta iota. split; [exact ZF|]. split.
      { rewrite C_EQ1. rewrite !PHI by phi_ok. rewrite DX_SDX. rewrite C_EQ1 in HCR. rewrite PHI in HCR by phi_ok. lia. }
      split; [exact ZP|]. split; [exact ZV|]. split; [rewrite ZL; lia|].
      rewrite ZL. exact (live_keep_refl _ _ _).
Qed.

End DeflA.
