(*              (Part D,           ): deflateInit2_ LAYER C, the block bookkeeping after the four array zallocs.
   - [nb5] / [nl5]: the table entries and the heap blocks deflateInit2_ adds (pending_buf, head, prev, window: each
     only when granted; then the state), newest first, as the replay leaves them ([dgo_sd]).
   - [dsF]: the model's state on the failure tail; deflateEnd frees exactly [map fst nb5] ([de_frees_dsF]), which are
     the front entries of the table and the list, so the frees leave the table and the list as before the call
     ([front_rems]).
   - the table's view of the five blocks ([nb5_dptr_*], [nb5_self]) and the ids' distinctness ([nb5_nodup]). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInitHookU ZdInitModelU ZdInitLibU ZdEndWalkU ZdEndWalk1U.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitFailU () := KReplay.lz_vm "##FoC47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4list00!sF,7Numbers7BinNums1N00C!sd;3appC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7LibInvD4oblkC;!soU4D17b2DU2Zd<ZdInitModelU2ob!sub:!su%LibU6isnone!vb=prod00!v#W6Malloc8ProgDeps4bptr!wS>Z00I45stdpp9bitvector;definitions2bv00K!x<?2!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z3add!tS>Z!t-I1K!ztA2!tN<4to_N!sdB1I4!sd&5Lists4List5NoDup!{v/!sb26option!w&/!sH:1K!t-=2I!}d72or!tH4!s@&eq!s@:5False00!v%34Znat3Z2N3injC!tX'9micromega;ZifyClasses7rew_iff!x==max!x=@1!t0B5mkrel!wu=of_N!#4o77iff_sym!uU9N2Z7inj!u2$!tODapp!sKB!vI:8ZifyInst7Inj_N_Z!sJDZ_ZK!x5;1I!{`F!}x?Z!}->8max_spec!yB83and!y@5!sc+2lt!sB>eI!ul5:ZM!vf,!sW$Proof00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7{<uni!t\?4kind!~C-!t|=4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!#59C2!t3E3!wF<8B!ul&C!yo@CZ!sT$Checker_sou!w{?bool!#7B=!sF%1!t@A=!t@0C!zk<4find!wTI!y=G3!#5W73not!tQ+!#9?,2In!#9V=1!sr,!sC%7ListDef3map!#CT<fstC<!#Al_;!#Al$FailU2NB3nb5!sxq8nb5_keys".
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** an array zalloc's outcome as the table's entry (none when denied) *)
Definition onb (o : option (bptr * Z * list byte)) (t req : Z) : list (N * (bptr * Z)) :=
  match o with None => [] | Some (q, _, _) => [(Z.to_N t, (q, req))] end.

Lemma dgo_sd : forall (d : DS) X i o req, ZdInitLibU.dgo (sd_blocks d X) i o req = sd_blocks d (onb o i req ++ X).
Proof.
  intros d X i [[[q A] b]|] req; cbn [ZdInitLibU.dgo onb app]; [|reflexivity].
  unfold ZdInitHookU.d_grant. rewrite ZiCopyWalkULem.d_blocks_sd, ZiCopyWalkULem.sd_blocks_sd_blocks. reflexivity.
Qed.

Lemma onb_keys : forall o t req, map fst (onb o t req) = oblk (ZdInitModelU.ob (ZdInitLibU.isnone o) t).
Proof. intros [[[q A] b]|] t req; reflexivity. Qed.

Lemma onb_rel : forall o t req, lbl_rel (onb o t req) (ZdInitLibU.oblkI o req).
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
  s_fail (ZdInitModelU.di_s5 garb bit cs n wr wb9 ml).

(** the fields dsF_fields reads, setter by setter (each a projection of one record; a setter that matches on its grant
    is split on the grant) *)
Lemma dsf_gr : forall garb b t, option_map fst (ZdInitModelU.gr garb b t) = ZdInitModelU.ob b t.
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
  /\ ds_window_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)
  /\ ds_prev_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n)
  /\ ds_head_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n)
  /\ ds_pending_buf_blk (dsF garb bit cs n wr wb9 ml) = ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n).
Proof.
  intros garb bit cs n wr wb9 ml. unfold dsF, ZdInitModelU.di_s5.
  (* field by field through the setters (dsf_* above) as explicit eq_trans chains, never unfolding the state (the
     16-case destruct over the unfolded state was 23.6 s u in z14; rewrite with these lemmas, which tries them against
     every same-head subterm up to conversion, 34.8 s u in g11) *)
  set (R1 := ZdInitModelU.gr garb (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)).
  set (R2 := ZdInitModelU.gr garb (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n)).
  set (R3 := ZdInitModelU.gr garb (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n)).
  set (R4 := ZdInitModelU.gr garb (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n)).
  set (X0 := s_setup (garb n) (Z.to_N n) cs wr wb9 ml).
  set (X1 := s_win X0 R1). set (X2 := s_prv X1 R2). set (X3 := s_hd X2 R3). set (X4 := s_lbs X3 ml).
  set (X5 := s_pb X4 R4).
  split; [exact (dsf_fail_st X5)|].
  split; [exact (eq_trans (dsf_fail_self X5) (eq_trans (dsf_pb_self X4 R4) (eq_trans (dsf_lbs_self X3 ml)
                  (eq_trans (dsf_hd_self X2 R3) (eq_trans (dsf_prv_self X1 R2) (eq_trans (dsf_win_self X0 R1)
                  (dsf_setup_self (garb n) (Z.to_N n) cs wr wb9 ml)))))))|].
  split; [exact (eq_trans (dsf_fail_win X5) (eq_trans (dsf_pb_win X4 R4) (eq_trans (dsf_lbs_win X3 ml)
                  (eq_trans (dsf_hd_win X2 R3) (eq_trans (dsf_prv_win X1 R2) (eq_trans (dsf_win_win X0 R1)
                  (dsf_gr garb (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n))))))))|].
  split; [exact (eq_trans (dsf_fail_prv X5) (eq_trans (dsf_pb_prv X4 R4) (eq_trans (dsf_lbs_prv X3 ml)
                  (eq_trans (dsf_hd_prv X2 R3) (eq_trans (dsf_prv_prv X1 R2)
                  (dsf_gr garb (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n)))))))|].
  split; [exact (eq_trans (dsf_fail_hd X5) (eq_trans (dsf_pb_hd X4 R4) (eq_trans (dsf_lbs_hd X3 ml)
                  (eq_trans (dsf_hd_hd X2 R3) (dsf_gr garb (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))))))|].
  exact (eq_trans (dsf_fail_pb X5) (eq_trans (dsf_pb_pb X4 R4)
           (dsf_gr garb (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n)))).
Qed.

(** strm->msg of the failure tail's result *)
Lemma sfail_msg : forall s, zs_msg (zr_strm (zret_of_cs (ds_strm (s_fail s)) Z_MEM_ERROR)) = MSG_ERR Z_MEM_ERROR.
Proof. intros s. reflexivity. Qed.

Lemma dsF_check : forall garb bit cs n wr wb9 ml, deflateStateCheck (dsF garb bit cs n wr wb9 ml) = false.
Proof. intros. unfold deflateStateCheck. rewrite (proj1 (dsF_fields garb bit cs n wr wb9 ml)). reflexivity. Qed.

Lemma de_frees_dsF : forall garb bit cs n wr wb9 ml,
  ZdEndWalk1U.de_frees (dsF garb bit cs n wr wb9 ml)
  = oblk (ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
    ++ oblk (ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
    ++ oblk (ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
    ++ oblk (ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [Z.to_N n].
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
    ZdInitLibU.oblkI ob rB ++ ZdInitLibU.oblkI oh rH ++ ZdInitLibU.oblkI op rW ++ ZdInitLibU.oblkI ow rW
    ++ [(q0, A0, r1)].

  Lemma nl5_in_w : forall q A b, ow = Some (q, A, b) -> In (q, A, rW) nl5.
  Proof.
    intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibU.oblkI In].
    right; right; right; left; left; reflexivity.
  Qed.
  Lemma nl5_in_p : forall q A b, op = Some (q, A, b) -> In (q, A, rW) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibU.oblkI In]. right; right; left; left; reflexivity. Qed.
  Lemma nl5_in_h : forall q A b, oh = Some (q, A, b) -> In (q, A, rH) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibU.oblkI In]. right; left; left; reflexivity. Qed.
  Lemma nl5_in_b : forall q A b, ob = Some (q, A, b) -> In (q, A, rB) nl5.
  Proof. intros q A b E. unfold nl5. rewrite E, !in_app_iff. cbn [ZdInitLibU.oblkI In]. left; left; reflexivity. Qed.
  Lemma nl5_in_s : In (q0, A0, r1) nl5.
  Proof. unfold nl5. rewrite !in_app_iff. cbn [In]. right; right; right; right; left; reflexivity. Qed.

  Lemma nb5_rel : lbl_rel nb5 nl5.
  Proof.
    unfold nb5, nl5. repeat (apply lbl_rel_app; [apply onb_rel|]). cbn. repeat split.
  Qed.

  Lemma nb5_keys : map fst nb5 = oblk (ZdInitModelU.ob (ZdInitLibU.isnone ob) (n + 4))
    ++ oblk (ZdInitModelU.ob (ZdInitLibU.isnone oh) (n + 3)) ++ oblk (ZdInitModelU.ob (ZdInitLibU.isnone op) (n + 2))
    ++ oblk (ZdInitModelU.ob (ZdInitLibU.isnone ow) (n + 1)) ++ [Z.to_N n].
  Proof. unfold nb5. rewrite !map_app, !onb_keys. reflexivity. Qed.

  Lemma nb5_ids : forall b, In b (map fst nb5) -> n <= Z.of_N b <= n + 4.
  Proof.
    intros b Hb. rewrite nb5_keys in Hb.
    destruct ob, oh, op, ow; cbn [ZdInitLibU.isnone ZdInitModelU.ob oblk app In] in Hb;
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
    ltac2:(KReplay.run1z (kr_t_ZdInitFailU ()) [] "#$sxp%1p%2p%3p%4p'2g0000g000NS1!s-$nS11O1g001LS12Q1!s1$iS13g0032S14g004AS15g005RS16Q16g0062g007;S17O2S18Q!ss$7Yg008<g008ZS19Q!s%$g009?S1:O1O1S1;O1!s$&2S1<p,2obO2g009dS1=p,1ng00:AS1>Q1;O1S1?O2S1@O2O1Q!tl$Q13Q14Q15Q!sd%hO2Q!s_%Q1>g00:_Q!t9'AO2S1B!sa=p!sa/!tz$!s_&CO2S1D!s_=w!s_1:!uC%EO2!vf$;DS1F!vf%;dS1Gp,1n!s?$<BS1HQ11O1O3S1IO3S1JO3S1KO3S1LO3Q10Q!wR&<bS1MQ11f0O2i201lpB0120!vM$g00=>S1NQ1<O1S1OQ!s1$Q!sV$!t~5f0O2S1PQ!vb'LO3O2f0!v\'Q!sfCg00=`S1QQ1<f2O2O2S1RQ!wW7PQ!w2'!uF$S!t60p!t6DQ!t1%5!t1%T!t1&S1U!sQ1R!t4&S1V!tM4!wx&!vr$WO3S1X!tR0w!tRK8O2O2!uZ8TQ!yf7RQ!yC7PQ!y$%Q!xX%YO3S1ZO3S1[!td+g00>BS1\!s\$GQ1@O1S1]Q!yT$!s7$BO1S1^!s7-DO1S1_!s7-EO1S1`!t2&aO3S1bO3S1cg00>^S1dg00?8S1e!sV$^Q1]O3S1fQ1dQ!s:&_!s:&g!s:-`!s:&h!s:-!{,&!s@&ig00?RS1jO2S1kO2S1lO2S1mO2S1n!s\$fQ1mQ1jf0Q1fg00?oS1oQ1BQ1@g00@LS1p!sJ$eQ17g00A3S1qg00APS1r!w'$S1sQ1qQ1r!wO$S1tO3S1ug00AnS1v!ta$7!tj%!|?$BSS1w!su%O1!sD$1g00C1!s9%Q1wf1O1Q1wf0O1O3!s_%f1f0O3g00CN!s1$2O3i211y!|z$1i221x!s1$2S1x!v[$7!t`%f0O2!s?'y!wk&zg00CoS1{!sL$!tk%7!wh$7f0!sS%Q1wQ1y!s@'!uo&DTS1|!sW%g00E7Q1G!tq$4!us'|!sW%g00E[S1}f0O4O2O3f0g00F?S1~!te+!sR+Q1}Q1r!sN$2g00FYS20Q!sO<>!t>%O2O2i231p!t{$3f0O1Q!s]=g00G!s_-!sZ,i241zn0112400030010123!s'$!vQ&21!xu$B!t%'BO2O<S22Q1]!v=$@O1S23Q!vhF21Q1@!s%$!sp%@!sp%4O<f0O4S25Q!yG$G\S26!y_+27Q!{|$H>S28g00HYS29!sD'!yD'tQ1@O3O2Q!sI$I5S2:!t6$r!sI0rO3O2O2S2;!s5$7Q!t5&BO2S2<Q1dQ28Q!t'&B!s`,sQ1B!t'&Q2:!v$$r!sD0!s~+=!s5$!uv%Hg00IQS2>O1Q10Q2>!{]$J=Q17f1O2S2?g00J[S2@!{i$g00K9S2Ag00K]S2B!s;'LHS2Cg00LgS2DQ2Dg00MGS2Eg00MgS2FQ!sQ&Q2CQ!sG$Q!sB$NKS2G!zE%O6S2H!ta$rO2S2Ig00OYS2Jg00P@!s>$:O2S2KO4g00PcS2LO7S2Mg00QCS2NQ2DO1Q!t79Q!t2$Q2IQ!su$QeS2O!s7$KQ!tA&AO2O3S2PO4Q2LO7O8g00RH!sr,EO2S2Qg00Rjf0f2Q1~g00S\S2Rg00T<S2S!w0%!s6%\f0f2O2Q2SO3dg00U!uN&f1O3O4S2Ti254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zd$8!u0$:!#36%S2U!s3%Q1=f1!u?%2pB1000pB1128f0p,1np,2N!sT$Vi297__arith!t'$9S2Wi2:2z6!s5$:i2;2H!s2%;i2<2z5!s2$<i2=2H!s2%=i2>2H0!s2$>Q!{u$Q27Q!zm,<Q!yy1Q!yt/Q2?Q!yc&Q2A!wu9MQ!x?MQ!x:3?!x:%X!x:+Q2QQ2T!w2%!v~%!vu%!vm-!vc1?!vc3Q2V!vK'Y!vE%!v?%!v9%!v3%!v,%f0O5!}%'B!~L$p-0!u|Z!uq@Pg00UgS2ZQ!u`+!vS'g00VN!sb7f3O6S2[!v0Ci2?4__p!z,%?!u6'!uJ%=f0!y{$S2\!s3&?O2S2]O3f!vP0!s+$?f0Q1jp,1nf1O3S2^!vc%i2@1H!s1$@!t1$@f0O1S2_Q1mQ1dQ1gQ1l!#=y%gQ1oQ1DQ1@Q1p!s5$!tU%!#9-$DO2S2`Q1tO3S2aQ!#=U2Q!#=P-xQ1_Q1y!#@y$2b!#8VJD!s%$!#8V$D!#8V$cQ1]Q23Q!#8_+dQ2a!{h16!tn,e!#7W0D!#79'2`Q1D!#7W-D!#7W-2`!#7W,f!s5$!|\~!|\=C!|\%g!|\]C!|\>h!|\/S2i!|_5Q!v|6eQ!v0+!}FOD!}F~2gQ!}A7Q!||E!|t<CO2S2jQ!|j;Q!|]'!s+$!|X0k!|O$dQ1hQ1k!|X&h!|X$E!|X'h!|X1EO2S2l!|X&m!|XD`!|X$EO1S2n!|XKE!s%$!|X%E!|X%o!|X4pQ2m!|X7!tn$q!|X1E!|:,lQ1E!|X/E!|X0l!|X-r!s5$!|X~!|X=!#U$&O3S2s!|]]!sm+!|b;t!{x/S2u!{{5Q!w-6qQ!v:+!|bOE!|b~2s!|bt!#YL'2v!|gU!|[$dQ1iQ1j!|d&iQ1o!#ZN$!|e%i!|e/p,1nO2S2w!|f&x!|fD!#Rk'y!s/%S2y!|mI!#Cj$1n!|o%!tG%O<S2z!|p4{Q2x!|p5!ty'|!|q/!s;%!|T'w!s5$!|s+!t<%!|t-w!|t-}!s5$!|tfM!|/Of1!{z<~!{8/S30!{;5Q!v86|Q!u@+!{zM!x}&!{{|K!{{mf0!{kWj!{e'n010!s#%!sE%S31f0O1S32n20!sB'2110!s3&!sL'3!sL%4!sL51!sL-5!sL%6!sLA7f0O1n2!s;%!sI7g00W2S38Q1nO1eQ38g00WKS39!|a$]Q1cO3O1eQ!#^l%^Q1b!#]\0^O3S3:!#]\0!s:$;!#]\6!s@$<Q1jO2S3=O2S3>O2S3?Q1dQ3:Q3>!#3?$3:!#FW&BQ1p!s5$!#C|'sO3S3@!#FLE2bQ2c!u%$zQ22!~?&3AQ3@!#NA/!#B47!sM6!#B4-W!{TK!u:%O3S3B!#B7~!#TH'!#8S`2jQ2\!{WBS3C!{Z3S3D!x$$dQ3;Q3=!x1&;!#B0&!x1%;!t2'l!x1&E!#A}E2nQ2o!x14FQ3E!wb1!#=[6!sM6!#=[-!x1NE!x1&G!#=^~!x1kv!x1G!#Pm3!w}$dQ!}Q$!x-&<!#=R'!x/%<!#:h,!x/$I!#=FK2yQ2z!x54JQ3I!wf0!#9n7!sM5!#9n/!x5L!uA&O3S3K!#9q~!x6if0!x5GL!x55!#9RAM!}f%N!#9+@O!#9+%!sI<Q38Q3?O1S3Pe!s2$9!#8l'O3O1S3Q!#9$'_Q1a!#8l0_O3S3R!#8l6!s@$S!#8l%TO2S3U!zT$RQ3T!zT&R!#3\&D!zS$R!#3\+2`O3S3V!#3\L!#8p%!zM'WQ3V!#840!#3\7!sM5!#3\-h!zMK!u:%O3S3X!#3\~!#W?'!#3\dj!zMDY!zM5T!x-$S!#3\+S!#3\'!x/%S!#3\+!x/%Z!#3\R!x52[Q3Z!wf0!#3\8!sM4!#3\/!x5L!uA&O3S3\!#3\~!x6if0!x5G]!x55!#3\A^!#36GUO1S3_!#36-_Q1a!#36$`!#36'`Q1I!~z7!y3$a!~z&b!ym$a!ym,a!ym+E!ym$a!ym-lO3S3c!ymS!#3,%!ym'dQ3c!~I0!ym9!sM4!ym0t!ymQEO3S3e!ym~Q!#Y_'!ymdv!ymDf!ymR!y>$bO1S3g!yJ/!$&S$O1S3h!yJ+!y;+!$1]$Q31Q38Q1j!#L@$!s`'!sL2O3O1eg00Wb!s5%5S3iO5S3jO5S3kO5O5!$--A9!$--;!sK-6O2O2S3lQ!$5$:!sN&!#Up$3mQ!$4o:!sN&0!tC%!$-a,3nO3S3oO3S3pO3O2ei2A2!#uc%A!#QI$!vD%!$-`'!$-X'_!sh&qO3S3rQ!$+n%!#my$kO2S3sO2S3t!s?&3s!|{%2_!s1$!sM&!s:&kQ!#QgBu!#3'Gt!wz1]Q3r!#Q713q!#P;&=O2S3v!s4+!~i&DQ!#@m@!t+$vO1S3w!#@J03q!yn%x!#@J-IQ3^!sL$TO1S3y!#4l1!zH&zeQ!yR%{!yMF7!yM-S3|!sN<4!y$%}!$68&3~!sQ<1!sy%!yP;2!$9j$O2S40!yQ041O3S42O3S43!yQ&B1on10112B01021112301!}p$Bi2C2x!$,J$Cf0O1!$7CC3l!u]'44!s?1m!{u740!u9&S45Q1YO3S46O3S47!$6w'!{07aO3S48!zz'lO2S49!s4+!zo,6!y%C49!z8348!#XI2aQ3O!sI$>O1S4:!#Fy1!#:i$4;eQ3j!xv4!xW+!x5+45Q!}q$4<O3S4=!wF$!}kA!wy$>!uS'kO2S4?!s4+!ua,4!uaD?!ua4>!ua3IQ3M!sI$=O1S4@!ua2!{^%4A!{^%!{Y3!$>:'V!ua,!z%%BO3S4C!ua$!y|;!z<=D2x!$4;$D!z<'!$@,?3m!z<+D!y~4!|a%4EQ1WO3S4FO!$?XE!{'+4EQ1ZO3S4G!zX7bQ37Q38Q1m!w+3!#M3$eQ3k!y3;4EQ3oO3S4H!x}<3qQ3u!s}$s!#6%3q!t-&{!wX;4EQ!~M%I!wJ@!~BO}!#;H04EQ!}l%J!v:7aQ35!v:$l!v:4a!u2&j!u2?!|9$K!|9=IQ33!t-$k!t-4I!t-&i!t-2!y3+4EQ!z^%L!z^X!zv=E2x4!t|$E!vp'!$I5?40!zv+MQ!$H^H4MQ!$G[H4MQ!$FF,!#fS/!#eZ?!#d=Ah!#FJ-i2F2z4!s2$Fi2G2H!s2%G!s+$!#e0I!#G=-F!se/f0O5Q3BQ!#bc54N!#bc@!#aFAt!tG/S4O!tJ5!#b0H!u1BGQ!#_cS!#^@A~!u/1P!u/7!#_&F!u/BKQ!#\]T4Q!w`%R!#DH?4S!#DHDPeQ!#\B2!#[b?!#ZE4!x@9!#ZlF!v7BXQ!#XGS!#V|4!w}9!#WKF!tlB\Q!#T~T4T!wWE_eQ!#Tc2!#TD@!#Ry4!uj9!#SHF!ujBeQ!#P{UgeQ3h!#I>%4U!#@c34MQ!#Mu%!#9o4^Q3qQ!#KO34NQ!{_AQ3weQ!#K424TQ3yeQ!#Jq&!tT5!#Hx%!#=Q_4MQ!#G|5^Q1aQ4SQ4:eQ4;eQ4U!tL6!#E~:^!u3$QQ4@eQ!#DF&!sc4!#D$X!t;$!#CzB4MQ!#CLIMQ!#C>5!#3XV!#955!zK&i2H2z3!s2$Hi2I2H!s2%I!{J'!#3|F!{>/H!se/!#3|m!#9>5!tE&S4V!tH5!#4?H!u/B!#4?WW!#4?~!#4?+!uj8!#4?F!ujB!#4?b!|Y6!#J?:!#3K$W!#3K/!sc4I!#3Ih!#IY4!w=X!zD6!vb&i2J2z2!s2$Ji2K2H!s2%K!waO!wU/J!se/!wai!v34!#Kd33i!sJ4!#K$p!s>;g00X>Q16!tJ$8O2!$e2$XZ!s6'g00Y7O4g00ZIO6o").
Qed.

  (** the table's view of each array pointer and of the state's block *)
  Ltac bm := cbn [nb5 nl5 onb ZdInitLibU.oblkI ZdInitLibU.isnone ZdInitModelU.ob ZdInitLibU.oval ZdEndWalk1U.dptr app bmap];
    repeat match goal with
           | |- context [(?x =? ?x)%N] => rewrite (N.eqb_refl x)
           | |- context [(?x =? ?y)%N] => rewrite (proj2 (N.eqb_neq x y)) by neqN
           end.

  Lemma nb5_dptr_w : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone ow) (n + 1)) (ZdInitLibU.oval ow).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_p : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone op) (n + 2)) (ZdInitLibU.oval op).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_h : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone oh) (n + 3)) (ZdInitLibU.oval oh).
  Proof.
    intros bl L. unfold nb5, nl5, ZdEndWalk1U.dptr.
    destruct ob as [[[q4 a4] b4]|], oh as [[[q3 a3] b3]|], op as [[[q2 a2] b2]|], ow as [[[q1 a1] b1]|];
      bm; try reflexivity; eexists; split; reflexivity.
  Qed.

  Lemma nb5_dptr_b : forall bl L, ZdEndWalk1U.dptr (nb5 ++ bl) (nl5 ++ L)
    (ZdInitModelU.ob (ZdInitLibU.isnone ob) (n + 4)) (ZdInitLibU.oval ob).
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
  cbn [nb5 nl5 onb ZdInitLibU.oblkI app bmap].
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
