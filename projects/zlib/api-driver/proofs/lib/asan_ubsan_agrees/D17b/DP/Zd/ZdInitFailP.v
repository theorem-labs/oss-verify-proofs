(*         (Part D, ZD_P_SMALLS,           ): the P twin of                   (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, the block bookkeeping after the four array zallocs.
   - [nb5] / [nl5]: the table entries and the heap blocks deflateInit2_ adds (pending_buf, head, prev, window: each
     only when granted; then the state), newest first, as the replay leaves them ([dgo_sd]).
   - [dsF]: the model's state on the failure tail; deflateEnd frees exactly [map fst nb5] ([de_frees_dsF]), which are
     the front entries of the table and the list, so the frees leave the table and the list as before the call
     ([front_rems]).
   - the table's view of the five blocks ([nb5_dptr_*], [nb5_self]) and the ids' distinctness ([nb5_nodup]). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitHookP ZdInitModelP ZdInitLibP ZdEndWalkP ZdEndWalk1P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.   (* image free: deflateEnd's replay names and bookkeeping (qualified only) *)
Import ListNotations.
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
(*     /      (             ): qualified LibRepU.x names -> D17b.DU.Tr2.LibRepP.x (the DU Tr2 LibRepP carries them), as       's ZdEndWalk1P; nothing else changed *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** an array zalloc's outcome as the table's entry (none when denied) *)
Definition onb (o : option (bptr * Z * list byte)) (t req : Z) : list (N * (bptr * Z)) :=
  match o with None => [] | Some (q, _, _) => [(Z.to_N t, (q, req))] end.

Lemma dgo_sd : forall (d : DS) X i o req, ZdInitLibP.dgo (sd_blocks d X) i o req = sd_blocks d (onb o i req ++ X).
Proof.
  intros d X i [[[q A] b]|] req; cbn [ZdInitLibP.dgo onb app]; [|reflexivity].
  unfold ZdInitHookP.d_grant. rewrite ZiCopyWalkPLem.d_blocks_sd, ZiCopyWalkPLem.sd_blocks_sd_blocks. reflexivity.
Qed.

Lemma onb_keys : forall o t req, map fst (onb o t req) = oblk (ZdInitModelP.ob (ZdInitLibP.isnone o) t).
Proof. intros [[[q A] b]|] t req; reflexivity. Qed.

Lemma onb_rel : forall o t req, lbl_rel (onb o t req) (ZdInitLibP.oblkI o req).
Proof. intros [[[q A] b]|] t req; cbn; repeat split. Qed.

Lemma nodup_app_intro {X} (l1 l2 : list X) :
  List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) -> List.NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros N1 N2 D; cbn [app]; [exact N2|].
  apply List.NoDup_cons_iff in N1 as [NI N1]. constructor.
  - intros H. apply in_app_or in H as [H|H]; [exact (NI H)| exact (D a (or_introl eq_refl) H)].
  - apply IH; [exact N1| exact N2| intros x Hx; apply D; right; exact Hx].
Qed.

(** frees of the front entries, in table order, leave the rest *)
Lemma front_rems : forall NB NL (bl : list (N * (bptr * Z))) L, lbl_rel NB NL ->
  brems (map fst NB) (NB ++ bl) = bl /\ lrems (map fst NB) (NB ++ bl) (NL ++ L) = L.
Proof.
  induction NB as [|[i [p k]] NB IH]; intros [|blk NL] bl L R; cbn in R; try contradiction.
  - split; reflexivity.
  - destruct R as (_ & _ & R). cbn [map app brems lrems]. unfold brem. cbn [blk_lookup blk_remove lrem].
    rewrite !N.eqb_refl. exact (IH NL bl L R).
Qed.

(** the model's state on the failure tail *)
Definition dsF (garb : Z -> Z -> Z) (bit : Z -> bool) (cs : cstrm) (n wr wb9 ml : Z) : deflate_state :=
  s_fail (ZdInitModelP.di_s5 garb bit cs n wr wb9 ml).

(** the fields dsF_fields reads, setter by setter (each a projection of one record; a setter that matches on its grant
    is split on the grant) *)
Lemma dsf_gr : forall garb b t, option_map fst (ZdInitModelP.gr garb b t) = ZdInitModelP.ob b t.
Proof. intros garb [|] t; reflexivity. Qed.
Lemma dsf_fail_st : forall s, ds_status (s_fail s) = FINISH_STATE. Proof. intros; reflexivity. Qed.
Lemma dsf_fail_self : forall s, ds_self_blk (s_fail s) = ds_self_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_fail_win : forall s, ds_window_blk (s_fail s) = ds_window_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_fail_prv : forall s, ds_prev_blk (s_fail s) = ds_prev_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_fail_hd : forall s, ds_head_blk (s_fail s) = ds_head_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_fail_pb : forall s, ds_pending_buf_blk (s_fail s) = ds_pending_buf_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_pb_self : forall s r, ds_self_blk (s_pb s r) = ds_self_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_pb_win : forall s r, ds_window_blk (s_pb s r) = ds_window_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_pb_prv : forall s r, ds_prev_blk (s_pb s r) = ds_prev_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_pb_hd : forall s r, ds_head_blk (s_pb s r) = ds_head_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_pb_pb : forall s r, ds_pending_buf_blk (s_pb s r) = option_map fst r.
Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_lbs_self : forall s ml, ds_self_blk (s_lbs s ml) = ds_self_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_lbs_win : forall s ml, ds_window_blk (s_lbs s ml) = ds_window_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_lbs_prv : forall s ml, ds_prev_blk (s_lbs s ml) = ds_prev_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_lbs_hd : forall s ml, ds_head_blk (s_lbs s ml) = ds_head_blk s. Proof. intros; reflexivity. Qed.
Lemma dsf_hd_self : forall s r, ds_self_blk (s_hd s r) = ds_self_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_hd_win : forall s r, ds_window_blk (s_hd s r) = ds_window_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_hd_prv : forall s r, ds_prev_blk (s_hd s r) = ds_prev_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_hd_hd : forall s r, ds_head_blk (s_hd s r) = option_map fst r. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_prv_self : forall s r, ds_self_blk (s_prv s r) = ds_self_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_prv_win : forall s r, ds_window_blk (s_prv s r) = ds_window_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_prv_prv : forall s r, ds_prev_blk (s_prv s r) = option_map fst r. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_win_self : forall s r, ds_self_blk (s_win s r) = ds_self_blk s. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_win_win : forall s r, ds_window_blk (s_win s r) = option_map fst r. Proof. intros s [[b g]|]; reflexivity. Qed.
Lemma dsf_setup_self : forall g0 b0 cs wr wb ml, ds_self_blk (s_setup g0 b0 cs wr wb ml) = b0.
Proof. intros; reflexivity. Qed.

Lemma dsF_fields : forall garb bit cs n wr wb9 ml,
  ds_status (dsF garb bit cs n wr wb9 ml) = FINISH_STATE /\ ds_self_blk (dsF garb bit cs n wr wb9 ml) = Z.to_N n
  /\ ds_window_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)
  /\ ds_prev_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)
  /\ ds_head_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)
  /\ ds_pending_buf_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n).
Proof.
  intros garb bit cs n wr wb9 ml. unfold dsF, ZdInitModelP.di_s5.
  (* field by field through the setters (dsf_* above) as explicit eq_trans chains, never unfolding the state (the
     16-case destruct over the unfolded state was 23.6 s u in z14; rewrite with these lemmas, which tries them against
     every same-head subterm up to conversion, 34.8 s u in g11) *)
  set (R1 := ZdInitModelP.gr garb (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)).
  set (R2 := ZdInitModelP.gr garb (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)).
  set (R3 := ZdInitModelP.gr garb (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n)).
  set (R4 := ZdInitModelP.gr garb (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)).
  set (X0 := s_setup (garb n) (Z.to_N n) cs wr wb9 ml).
  set (X1 := s_win X0 R1). set (X2 := s_prv X1 R2). set (X3 := s_hd X2 R3). set (X4 := s_lbs X3 ml).
  set (X5 := s_pb X4 R4).
  split; [exact (dsf_fail_st X5)|].
  split; [exact (eq_trans (dsf_fail_self X5) (eq_trans (dsf_pb_self X4 R4) (eq_trans (dsf_lbs_self X3 ml)
                  (eq_trans (dsf_hd_self X2 R3) (eq_trans (dsf_prv_self X1 R2) (eq_trans (dsf_win_self X0 R1)
                  (dsf_setup_self (garb n) (Z.to_N n) cs wr wb9 ml)))))))|].
  split; [exact (eq_trans (dsf_fail_win X5) (eq_trans (dsf_pb_win X4 R4) (eq_trans (dsf_lbs_win X3 ml)
                  (eq_trans (dsf_hd_win X2 R3) (eq_trans (dsf_prv_win X1 R2) (eq_trans (dsf_win_win X0 R1)
                  (dsf_gr garb (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n))))))))|].
  split; [exact (eq_trans (dsf_fail_prv X5) (eq_trans (dsf_pb_prv X4 R4) (eq_trans (dsf_lbs_prv X3 ml)
                  (eq_trans (dsf_hd_prv X2 R3) (eq_trans (dsf_prv_prv X1 R2)
                  (dsf_gr garb (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n)))))))|].
  split; [exact (eq_trans (dsf_fail_hd X5) (eq_trans (dsf_pb_hd X4 R4) (eq_trans (dsf_lbs_hd X3 ml)
                  (eq_trans (dsf_hd_hd X2 R3) (dsf_gr garb (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))))))|].
  exact (eq_trans (dsf_fail_pb X5) (eq_trans (dsf_pb_pb X4 R4)
           (dsf_gr garb (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n)))).
Qed.

(** strm->msg of the failure tail's result *)
Lemma sfail_msg : forall s, zs_msg (zr_strm (zret_of_cs (ds_strm (s_fail s)) Z_MEM_ERROR)) = MSG_ERR Z_MEM_ERROR.
Proof. intros s. reflexivity. Qed.

Lemma dsF_check : forall garb bit cs n wr wb9 ml, deflateStateCheck (dsF garb bit cs n wr wb9 ml) = false.
Proof. intros. unfold deflateStateCheck. rewrite (proj1 (dsF_fields garb bit cs n wr wb9 ml)). reflexivity. Qed.

Lemma de_frees_dsF : forall garb bit cs n wr wb9 ml,
  ZdEndWalk1U.de_frees (dsF garb bit cs n wr wb9 ml)
  = oblk (ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))
    ++ oblk (ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))
    ++ oblk (ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))
    ++ oblk (ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [Z.to_N n].
Proof.
  intros. destruct (dsF_fields garb bit cs n wr wb9 ml) as (_ & E1 & E2 & E3 & E4 & E5).
  unfold ZdEndWalk1U.de_frees. rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

Section NB.
  Variables (ow op oh ob : option (bptr * Z * list byte)) (n : Z) (q0 : bptr) (A0 rW rH rB r1 : Z).
  Hypothesis N0 : 0 <= n.

  (** the entries and blocks deflateInit2_ adds, newest first *)
  Definition nb5 : list (N * (bptr * Z)) :=
    onb ob (n + 4) rB ++ onb oh (n + 3) rH ++ onb op (n + 2) rW ++ onb ow (n + 1) rW ++ [(Z.to_N n, (q0, r1))].
  Definition nl5 : list block :=
    ZdInitLibP.oblkI ob rB ++ ZdInitLibP.oblkI oh rH ++ ZdInitLibP.oblkI op rW ++ ZdInitLibP.oblkI ow rW
    ++ [(q0, A0, r1)].

  Lemma nl5_in_w : forall q A b, ow = Some (q, A, b) -> In (q, A, rW) nl5.
  Proof.
    intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibP.oblkI In].
    right; right; right; left; left; reflexivity.
  Qed.
  Lemma nl5_in_p : forall q A b, op = Some (q, A, b) -> In (q, A, rW) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibP.oblkI In]. right; right; left; left; reflexivity. Qed.
  Lemma nl5_in_h : forall q A b, oh = Some (q, A, b) -> In (q, A, rH) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibP.oblkI In]. right; left; left; reflexivity. Qed.
  Lemma nl5_in_b : forall q A b, ob = Some (q, A, b) -> In (q, A, rB) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibP.oblkI In]. left; left; reflexivity. Qed.
  Lemma nl5_in_s : In (q0, A0, r1) nl5.
  Proof. unfold nl5. rewrite !in_app_iff. cbn [In]. right; right; right; right; left; reflexivity. Qed.

  Lemma nb5_rel : lbl_rel nb5 nl5.
  Proof.
    unfold nb5, nl5. repeat (apply lbl_rel_app; [apply onb_rel|]). cbn. repeat split.
  Qed.

  Lemma nb5_keys : map fst nb5 = oblk (ZdInitModelP.ob (ZdInitLibP.isnone ob) (n + 4))
    ++ oblk (ZdInitModelP.ob (ZdInitLibP.isnone oh) (n + 3)) ++ oblk (ZdInitModelP.ob (ZdInitLibP.isnone op) (n + 2))
    ++ oblk (ZdInitModelP.ob (ZdInitLibP.isnone ow) (n + 1)) ++ [Z.to_N n].
  Proof. unfold nb5. rewrite !map_app, !onb_keys. reflexivity. Qed.

  Lemma nb5_ids : forall b, In b (map fst nb5) -> n <= Z.of_N b <= n + 4.
  Proof.
    intros b Hb. rewrite nb5_keys in Hb.
    destruct ob, oh, op, ow; cbn [ZdInitLibP.isnone ZdInitModelP.ob oblk app In] in Hb;
      repeat (destruct Hb as [Hb|Hb]; [subst b; rewrite Z2N.id by lia; lia|]); destruct Hb.
  Qed.

  Ltac neqN := intros E; apply Z2N.inj in E; lia.

  Ltac nin := let H := fresh "H" in intros H;
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H as [H|H]
           | H : False |- _ => destruct H
           | H : Z.to_N _ = Z.to_N _ |- _ => apply Z2N.inj in H; lia
           end.

  Lemma nb5_nodup : List.NoDup (map fst nb5).
  Proof.
    rewrite nb5_keys.
    destruct ob as [x4|], oh as [x3|], op as [x2|], ow as [x1|];
      cbn [ZdInitLibP.isnone ZdInitModelP.ob oblk app];
      repeat (apply List.NoDup_cons; [cbn [In]; nin|]); apply List.NoDup_nil.
  Qed.

  (** the table's view of each array pointer and of the state's block *)
  (* P: dptr is ZdEndWalk1U's (image free), so the map it unfolds to is D17b.DU.Tr2.LibRepP.bmap, not the imported D17b.DP.Tr2.LibRepP.bmap *)
  Ltac bm := cbn [nb5 nl5 onb ZdInitLibP.oblkI ZdInitLibP.isnone ZdInitModelP.ob ZdInitLibP.oval ZdEndWalk1U.dptr app bmap
                  D17b.DU.Tr2.LibRepP.bmap];
    repeat match goal with
           | |- context [(?x =? ?x)%N] => rewrite (N.eqb_refl x)
           | |- context [(?x =? ?y)%N] => rewrite (proj2 (N.eqb_neq x y)) by neqN
           end.

  Lemma nb5_dptr_w : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone ow) (n + 1)) (ZdInitLibP.oval ow).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_p : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone op) (n + 2)) (ZdInitLibP.oval op).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_h : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone oh) (n + 3)) (ZdInitLibP.oval oh).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_b : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelP.ob (ZdInitLibP.isnone ob) (n + 4)) (ZdInitLibP.oval ob).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_self : forall bl L, bmap (nb5 ++ bl) (nl5 ++ L) (Z.to_N n) = Some (q0, A0, r1).
  Proof.
    intros bl L. unfold nb5, nl5.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; reflexivity.
  Qed.

  (** the new ids are not the old table's (all below n) *)
  Lemma nb5_nodup_app : forall bl, ids_ok bl n -> List.NoDup (map fst (nb5 ++ bl)).
  Proof.
    intros bl (FI & ND). rewrite map_app. apply nodup_app_intro; [exact nb5_nodup| exact ND|].
    intros b Hb Hb'. apply nb5_ids in Hb. apply in_map_iff in Hb' as (x & Ex & Hx).
    pose proof (proj1 (Forall_forall _ _) FI x Hx) as R. cbn beta in R. rewrite Ex in R. lia.
  Qed.
End NB.

(** all four granted: the table's five lookups *)
Lemma nb5_all : forall qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 rW rH rB r1 bl L, 0 <= n ->
  let T := nb5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) n q0 rW rH rB r1 ++ bl in
  let K := nl5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) q0 A0 rW rH rB r1 ++ L in
  bmap T K (Z.to_N n) = Some (q0, A0, r1) /\ bmap T K (Z.to_N (n + 1)) = Some (qW, Aw, rW)
  /\ bmap T K (Z.to_N (n + 2)) = Some (qP, Ap, rW) /\ bmap T K (Z.to_N (n + 3)) = Some (qH, Ah, rH)
  /\ bmap T K (Z.to_N (n + 4)) = Some (qB, Ab, rB).
Proof.
  intros qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 A0 rW rH rB r1 bl L N0 T K. unfold T, K.
  cbn [nb5 nl5 onb ZdInitLibP.oblkI app bmap].
  repeat match goal with
         | |- context [(?x =? ?x)%N] => rewrite (N.eqb_refl x)
         | |- context [(?x =? ?y)%N] => rewrite (proj2 (N.eqb_neq x y)) by (intros E; apply Z2N.inj in E; lia)
         end.
  repeat split; reflexivity.
Qed.

Lemma nl5_all : forall qW Aw bW qP Ap bP qH Ah bH qB Ab bB q0 A0 rW rH rB r1,
  nl5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) q0 A0 rW rH rB r1
  = [(qB, Ab, rB); (qH, Ah, rH); (qP, Ap, rW); (qW, Aw, rW); (q0, A0, r1)].
Proof. reflexivity. Qed.

Lemma nb5_all_keys : forall qW Aw bW qP Ap bP qH Ah bH qB Ab bB n q0 rW rH rB r1,
  map fst (nb5 (Some (qW, Aw, bW)) (Some (qP, Ap, bP)) (Some (qH, Ah, bH)) (Some (qB, Ab, bB)) n q0 rW rH rB r1)
  = [Z.to_N (n + 4); Z.to_N (n + 3); Z.to_N (n + 2); Z.to_N (n + 1); Z.to_N n].
Proof. reflexivity. Qed.
