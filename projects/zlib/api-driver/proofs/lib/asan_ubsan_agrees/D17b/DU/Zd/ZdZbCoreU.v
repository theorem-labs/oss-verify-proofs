(*              (ZBLK0,          ,           ): deflate() at a flush other than Z_NO_FLUSH, at a nonzero level, from
   a state with block_start <= strstart. The result keeps strstart / block_start / lookahead / sym_next, or has no
   symbols, or has block_start < strstart.
   - The front and the tail keep pf6 (ZdZbFrontU). A return before the blocks, or the idle tail, keeps all four.
   - The blocks run the compress function (ZdZbLzU.cfunc_z): no symbols, or need_more with a positive span. The
     epilogue keeps sym_next. A need_more epilogue only sets last_flush.
   No invariant beyond the span's sign is read, so the record path needs no record-free copy: deflate_core_g_front
   holds for every header record. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdCpPrimU ZdZbFrontU ZdZbLzU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sn_tr_align : forall x, ds_sym_next (tr_align x) = ds_sym_next x.
Proof. intros x. exact (kp_sym_next _ _ (kp_tr_align x)). Qed.
Lemma sn_tr_stored_block : forall x a b c, ds_sym_next (tr_stored_block x a b c) = ds_sym_next x.
Proof. intros x a b c. exact (kp_sym_next _ _ (kp_tr_stored_block x a b c)). Qed.

(** the blocks' epilogue, innermost first (ZdCpCoreU's dng1 with sym_next for the measure) *)
Local Ltac skgen T E := let H := fresh "K" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac skg1 := match goal with
  | |- context [set_insert (set_block_start (set_strstart ?x 0) 0) 0] => is_var x;
      skgen (set_insert (set_block_start (set_strstart x 0) 0) 0)
            (eq_refl : ds_sym_next (set_insert (set_block_start (set_strstart x 0) 0) 0) = ds_sym_next x)
  | |- context [flush_pending ?x] => is_var x; skgen (flush_pending x) (sn_fp x)
  | |- context [tr_align ?x] => is_var x; skgen (tr_align x) (sn_tr_align x)
  | |- context [tr_stored_block ?x ?a ?b ?c] => is_var x; skgen (tr_stored_block x a b c) (sn_tr_stored_block x a b c)
  | |- context [clear_hash ?x] => is_var x;
      skgen (clear_hash x) (eq_refl : ds_sym_next (clear_hash x) = ds_sym_next x)
  | |- context [set_status ?x ?v] => is_var x;
      skgen (set_status x v) (eq_refl : ds_sym_next (set_status x v) = ds_sym_next x)
  | |- context [set_last_flush ?x ?v] => is_var x;
      skgen (set_last_flush x v) (eq_refl : ds_sym_next (set_last_flush x v) = ds_sym_next x)
  end.
Local Ltac dnpcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        end end
  end).

(** the blocks at a nonzero level: no symbols, or a positive span *)
Lemma blocks_z : forall t f, f <> Z_NO_FLUSH -> ds_level t <> 0 -> 0 <= span t ->
  ds_sym_next (fst (blocks_body t f)) = 0 \/ 0 < span (fst (blocks_body t f)).
Proof.
  intros t f NF L0 S0. unfold blocks_body.
  pose proof (cfunc_z t f NF L0 S0) as C.
  destruct (run_compress_func t f) as [s1 bs]. cbn [fst snd] in C.
  destruct C as [C | (C1 & C2)].
  - left. destruct bs; cbn [block_state_eqb orb]; cbv zeta; dnpcase; cbn [fst]; repeat skg1; congruence.
  - right. subst bs. cbn [block_state_eqb orb]. cbv zeta. destruct (_ =? 0); cbn [fst]; exact C2.
Qed.

(** the front of deflate_core_g keeps pf6, whichever way it ends (ZdCpCoreU.p5_front_g) *)
Lemma p6_front_g : forall gzh s flush,
  match front_spec_g gzh s flush with FrontRet a _ => pf6 a = pf6 s | FrontBlocks a => pf6 a = pf6 s
                                     | FrontIdle a => pf6 a = pf6 s end.
Proof.
  intros gzh s flush. unfold front_spec_g.
  pose proof (fun a c E => p6_f1 s flush a c E) as P1.
  destruct (f1_spec s flush) as [[a c]|]; [exact (P1 a c eq_refl) |].
  pose proof (p6_f2 s flush) as Q2.
  destruct (f2_spec s flush) as [a c | a | a]; cbn [ZdHdrpApiU.f2_st'] in Q2; [exact Q2 | |].
  - pose proof (p6_f3g gzh a) as Q3. destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in Q3; [congruence |].
    unfold blocks_or_idle. destruct (blocks_cond b flush); [congruence |]. destruct (flush =? Z_NO_FLUSH); congruence.
  - unfold blocks_or_idle. destruct (blocks_cond a flush); [exact Q2 |]. destruct (flush =? Z_NO_FLUSH); exact Q2.
Qed.

Lemma pf6_parts : forall x y, pf6 y = pf6 x ->
  ds_strstart y = ds_strstart x /\ ds_block_start y = ds_block_start x /\ ds_lookahead y = ds_lookahead x
  /\ ds_level y = ds_level x /\ ds_sym_next y = ds_sym_next x.
Proof. unfold pf6. intros x y E. injection E as E1 E2 E3 E4 E5 E6. repeat split; assumption. Qed.

(** deflate_core_g at a nonzero level, for every header record *)
Theorem zb_core_g : forall gzh s f, f <> Z_NO_FLUSH -> ds_level s <> 0 -> 0 <= span s ->
  pf6 (fst (deflate_core_g gzh s f)) = pf6 s
  \/ ds_sym_next (fst (deflate_core_g gzh s f)) = 0 \/ 0 < span (fst (deflate_core_g gzh s f)).
Proof.
  intros gzh s f NF L0 S0. rewrite deflate_core_g_front.
  pose proof (p6_front_g gzh s f) as QF.
  destruct (front_spec_g gzh s f) as [a rc | t | t].
  - left. cbn [fst]. exact QF.
  - destruct (pf6_parts _ _ QF) as (E1 & E2 & _ & E4 & _).
    assert (St : 0 <= span t) by (unfold span in *; lia).
    pose proof (blocks_z t f NF ltac:(rewrite E4; exact L0) St) as B.
    destruct (blocks_body t f) as [s2 [rc|]]; cbn [fst] in B |- *; right; [exact B |].
    destruct (pf6_parts _ _ (p6_tail s2 f)) as (T1 & T2 & _ & _ & T5).
    unfold span in *. rewrite T1, T2, T5. exact B.
  - left. cbn [fst]. pose proof (p6_tail t f) as T. congruence.
Qed.

(** deflate_gm at a nonzero level: the result keeps the four fields of the input, or has no symbols, or has
    block_start < strstart *)
Theorem zblk0_model : forall gzh ds zc f, f <> Z_NO_FLUSH -> ds_level ds <> 0 ->
  ds_block_start ds <= ds_strstart ds ->
  (ds_strstart (fst (deflate_gm gzh ds zc f)) = ds_strstart ds
   /\ ds_block_start (fst (deflate_gm gzh ds zc f)) = ds_block_start ds
   /\ ds_lookahead (fst (deflate_gm gzh ds zc f)) = ds_lookahead ds
   /\ ds_sym_next (fst (deflate_gm gzh ds zc f)) = ds_sym_next ds)
  \/ ds_sym_next (fst (deflate_gm gzh ds zc f)) = 0
  \/ ds_block_start (fst (deflate_gm gzh ds zc f)) < ds_strstart (fst (deflate_gm gzh ds zc f)).
Proof.
  intros gzh ds zc f NF L0 B0. rewrite !ZdDeflResGU.gm_fstG.
  set (s0 := set_strm ds (cstrm_of_call zc)).
  assert (E0 : ds_strstart s0 = ds_strstart ds /\ ds_block_start s0 = ds_block_start ds
               /\ ds_lookahead s0 = ds_lookahead ds /\ ds_sym_next s0 = ds_sym_next ds /\ ds_level s0 = ds_level ds)
    by (unfold s0; repeat split).
  destruct E0 as (E1 & E2 & E3 & E4 & E5).
  destruct (zb_core_g gzh s0 f NF ltac:(rewrite E5; exact L0) ltac:(unfold span; lia)) as [K | [K | K]].
  - left. destruct (pf6_parts _ _ K) as (K1 & K2 & K3 & _ & K6). rewrite K1, K2, K3, K6.
    split; [exact E1 |]. split; [exact E2 |]. split; [exact E3 | exact E4].
  - right; left; exact K.
  - right; right. unfold span in K. lia.
Qed.
