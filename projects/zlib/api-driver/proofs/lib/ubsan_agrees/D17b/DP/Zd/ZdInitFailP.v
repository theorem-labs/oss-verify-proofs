(*         (Part D, ZD_P_SMALLS,           ): the P twin of                   (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, the block bookkeeping after the four array zallocs.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdInitHookP ZdInitModelP ZdInitLibP ZdEndWalkP ZdEndWalk1P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.   (* image free: deflateEnd's replay names and bookkeeping (qualified only) *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitFailP () := KReplay.lz_vm "##MOC47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4list00!sF,7Numbers7BinNums1N00C!sd;3appC99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7LibInvD4oblkC;!soU4D17b2DP2Zd<ZdInitModelP2ob!sub:!su%LibP6isnone!vb=prod00!v#W6Malloc8ProgDeps4bptr!wS>Z00I45stdpp9bitvector;definitions2bv00K!x<?2!sD=8positive!sKI3C56Stdlib6ZArith6BinInt1Z3add!tS>Z!t-I1K!ztA2!tN<4to_N!sdB1I4!sd&5Lists4List5NoDup!{v/!sb26option!w&/!sH:1K!t-=2I!}d72or!tH4!s@&eq!s@:5False00!v%34Znat3Z2N3injC!tX'9micromega;ZifyClasses7rew_iff!x==max!x=@1!t0B5mkrel!wu=of_N!#4o77iff_sym!uU9N2Z7inj!u2$!tODapp!sKB!vI:8ZifyInst7Inj_N_Z!sJDZ_ZK!x5;1I!{`F!}x?Z!}->8max_spec!yB83and!y@5!sc+2lt!sB>eI!ul5:ZM!vf,!sW$Proof00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7{<uni!t\?4kind!~C-!t|=4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!#59C2!t3E3!wF<8B!ul&C!yo@CZ!sT$Checker_sou!w{?bool!#7B=!sF%1!t@A=!t@0C!zk<4find!wTI!y=G3!#5W73not!tQ+!#9?,2In!#9V=1!sr,!sC%7ListDef3map!#CT<fstC<!#Al_;!#Al$FailP2NB3nb5!sxq8nb5_keys!#BL]<!s,%Blocks5blockC:!tsZ!#FH-RepP4bmap!#EQa!ui/3onb!{5=prod01!#Fhl5oblkI!#8T+N!#8T'Nat1N3eqb!|jB2!{+85proj2!s~<7eqb_neq!sG<8eqb_refl!z]sl5".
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
    ltac2:(KReplay.run1z (kr_t_ZdInitFailP ()) [] "#$sxp%1p%2p%3p%4p'2g0000g000NS1!s-$nS11O1g001LS12Q1!s1$iS13g0032S14g004AS15g005RS16Q16g0062g007;S17O2S18Q!ss$7Yg008<g008ZS19Q!s%$g009?S1:O1O1S1;O1!s$&2S1<p,2obO2g009dS1=p,1ng00:AS1>Q1;O1S1?O2S1@O2O1Q!tl$Q13Q14Q15Q!sd%hO2Q!s_%Q1>g00:_Q!t9'AO2S1B!sa=p!sa/!tz$!s_&CO2S1D!s_=w!s_1:!uC%EO2!vf$;DS1F!vf%;dS1Gp,1n!s?$<BS1HQ11O1O3S1IO3S1JO3S1KO3S1LO3Q10Q!wR&<bS1MQ11f0O2i201lpB0120!vM$g00=>S1NQ1<O1S1OQ!s1$Q!sV$!t~5f0O2S1PQ!vb'LO3O2f0!v\'Q!sfCg00=`S1QQ1<f2O2O2S1RQ!wW7PQ!w2'!uF$S!t60p!t6DQ!t1%5!t1%T!t1&S1U!sQ1R!t4&S1V!tM4!wx&!vr$WO3S1X!tR0w!tRK8O2O2!uZ8TQ!yf7RQ!yC7PQ!y$%Q!xX%YO3S1ZO3S1[!td+g00>BS1\!s\$GQ1@O1S1]Q!yT$!s7$BO1S1^!s7-DO1S1_!s7-EO1S1`!t2&aO3S1bO3S1cg00>^S1dg00?8S1e!sV$^Q1]O3S1fQ1dQ!s:&_!s:&g!s:-`!s:&h!s:-!{,&!s@&ig00?RS1jO2S1kO2S1lO2S1mO2S1n!s\$fQ1mQ1jf0Q1fg00?oS1oQ1BQ1@g00@LS1p!sJ$eQ17g00A3S1qg00APS1r!w'$S1sQ1qQ1r!wO$S1tO3S1ug00AnS1v!ta$7!tj%!|?$BSS1w!su%O1!sD$1g00C1!s9%Q1wf1O1Q1wf0O1O3!s_%f1f0O3g00CN!s1$2O3i211y!|z$1i221x!s1$2S1x!v[$7!t`%f0O2!s?'y!wk&zg00CoS1{!sL$!tk%7!wh$7f0!sS%Q1wQ1y!s@'!uo&DTS1|!sW%g00E7Q1G!tq$4!us'|!sW%g00E[S1}f0O4O2O3f0g00F?S1~!te+!sR+Q1}Q1r!sN$2g00FYS20Q!sO<>!t>%O2O2i231p!t{$3f0O1Q!s]=g00G!s_-!sZ,i241zn0112400030010123!s'$!vQ&21!xu$B!t%'BO2O<S22Q1]!v=$@O1S23Q!vhF21Q1@!s%$!sp%@!sp%4O<f0O4S25Q!yG$G\S26!y_+27Q!{|$H>S28g00HYS29!sD'!yD'tQ1@O3O2Q!sI$I5S2:!t6$r!sI0rO3O2O2S2;!s5$7Q!t5&BO2S2<Q1dQ28Q!t'&B!s`,sQ1B!t'&Q2:!v$$r!sD0!s~+=!s5$!uv%Hg00IQS2>O1Q10Q2>!{]$J=Q17f1O2S2?g00J[S2@!{i$g00K9S2Ag00K]S2B!s;'LHS2Cg00LgS2DQ2Dg00MGS2Eg00MgS2FQ!sQ&Q2CQ!sG$Q!sB$NKS2G!zE%O6S2H!ta$rO2S2Ig00OYS2Jg00P@!s>$:O2S2KO4g00PcS2LO7S2Mg00QCS2NQ2DO1Q!t79Q!t2$Q2IQ!su$QeS2O!s7$KQ!tA&AO2O3S2PO4Q2LO7O8g00RH!sr,EO2S2Qg00Rjf0f2Q1~g00S\S2Rg00T<S2S!w0%!s6%\f0f2O2Q2SO3dg00U!uN&f1O3O4S2Ti254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zd$8!u0$:!#36%S2U!s3%Q1=f1!u?%2pB1000pB1128f0p,1np,2N!sT$Vi297__arith!t'$9S2Wi2:2z6!s5$:i2;2H!s2%;i2<2z5!s2$<i2=2H!s2%=i2>2H0!s2$>Q!{u$Q27Q!zm,<Q!yy1Q!yt/Q2?Q!yc&Q2A!wu9MQ!x?MQ!x:3?!x:%X!x:+Q2QQ2T!w2%!v~%!vu%!vm-!vc1?!vc3Q2V!vK'Y!vE%!v?%!v9%!v3%!v,%f0O5!}%'B!~L$p-0!u|Z!uq@Pg00UgS2ZQ!u`+!vS'g00VN!sb7f3O6S2[!v0Ci2?4__p!z,%?!u6'!uJ%=f0!y{$S2\!s3&?O2S2]O3f!vP0!s+$?f0Q1jp,1nf1O3S2^!vc%i2@1H!s1$@!t1$@f0O1S2_Q1mQ1dQ1gQ1l!#=y%gQ1oQ1DQ1@Q1p!s5$!tU%!#9-$DO2S2`Q1tO3S2aQ!#=U2Q!#=P-xQ1_Q1y!#@y$2b!#8VJD!s%$!#8V$D!#8V$cQ1]Q23Q!#8_+dQ2a!{h16!tn,e!#7W0D!#79'2`Q1D!#7W-D!#7W-2`!#7W,f!s5$!|\~!|\=C!|\%g!|\]C!|\>h!|\/S2i!|_5Q!v|6eQ!v0+!}FOD!}F~2gQ!}A7Q!||E!|t<CO2S2jQ!|j;Q!|]'!s+$!|X0k!|O$dQ1hQ1k!|X&h!|X$E!|X'h!|X1EO2S2l!|X&m!|XD`!|X$EO1S2n!|XKE!s%$!|X%E!|X%o!|X4pQ2m!|X7!tn$q!|X1E!|:,lQ1E!|X/E!|X0l!|X-r!s5$!|X~!|X=!#U$&O3S2s!|]]!sm+!|b;t!{x/S2u!{{5Q!w-6qQ!v:+!|bOE!|b~2s!|bt!#YL'2v!|gU!|[$dQ1iQ1j!|d&iQ1o!#ZN$!|e%i!|e/p,1nO2S2w!|f&x!|fD!#Rk'y!s/%S2y!|mI!#Cj$1n!|o%!tG%O<S2z!|p4{Q2x!|p5!ty'|!|q/!s;%!|T'w!s5$!|s+!t<%!|t-w!|t-}!s5$!|tfM!|/Of1!{z<~!{8/S30!{;5Q!v86|Q!u@+!{zM!x}&!{{|K!{{mf0!{kWj!{e'n010!s#%!sE%S31f0O1S32n20!sB'2110!s3&!sL'3!sL%4!sL51!sL-5!sL%6!sLA7f0O1n2!s;%!sI7g00W2S38Q1nO1eQ38g00WKS39!|a$]Q1cO3O1eQ!#^l%^Q1b!#]\0^O3S3:!#]\0!s:$;!#]\6!s@$<Q1jO2S3=O2S3>O2S3?Q1dQ3:Q3>!#3?$3:!#FW&BQ1p!s5$!#C|'sO3S3@!#FLE2bQ2c!u%$zQ22!~?&3AQ3@!#NA/!#B47!sM6!#B4-W!{TK!u:%O3S3B!#B7~!#TH'!#8S`2jQ2\!{WBS3C!{Z3S3D!x$$dQ3;Q3=!x1&;!#B0&!x1%;!t2'l!x1&E!#A}E2nQ2o!x14FQ3E!wb1!#=[6!sM6!#=[-!x1NE!x1&G!#=^~!x1kv!x1G!#Pm3!w}$dQ!}Q$!x-&<!#=R'!x/%<!#:h,!x/$I!#=FK2yQ2z!x54JQ3I!wf0!#9n7!sM5!#9n/!x5L!uA&O3S3K!#9q~!x6if0!x5GL!x55!#9RAM!}f%N!#9+@O!#9+%!sI<Q38Q3?O1S3Pe!s2$9!#8l'O3O1S3Q!#9$'_Q1a!#8l0_O3S3R!#8l6!s@$S!#8l%TO2S3U!zT$RQ3T!zT&R!#3\&D!zS$R!#3\+2`O3S3V!#3\L!#8p%!zM'WQ3V!#840!#3\7!sM5!#3\-h!zMK!u:%O3S3X!#3\~!#W?'!#3\dj!zMDY!zM5T!x-$S!#3\+S!#3\'!x/%S!#3\+!x/%Z!#3\R!x52[Q3Z!wf0!#3\8!sM4!#3\/!x5L!uA&O3S3\!#3\~!x6if0!x5G]!x55!#3\A^!#36GUO1S3_!#36-_Q1a!#36$`!#36'`Q1I!~z7!y3$a!~z&b!ym$a!ym,a!ym+E!ym$a!ym-lO3S3c!ymS!#3,%!ym'dQ3c!~I0!ym9!sM4!ym0t!ymQEO3S3e!ym~Q!#Y_'!ymdv!ymDf!ymR!y>$bO1S3g!yJ/!$&S$O1S3h!yJ+!y;+!$1]$Q31Q38Q1j!#L@$!s`'!sL2O3O1eg00Wb!s5%5S3iO5S3jO5S3kO5O5!$--A9!$--;!sK-6O2O2S3lQ!$5$:!sN&!#Up$3mQ!$4o:!sN&0!tC%!$-a,3nO3S3oO3S3pO3O2ei2A2!#uc%A!#QI$!vD%!$-`'!$-X'_!sh&qO3S3rQ!$+n%!#my$kO2S3sO2S3t!s?&3s!|{%2_!s1$!sM&!s:&kQ!#QgBu!#3'Gt!wz1]Q3r!#Q713q!#P;&=O2S3v!s4+!~i&DQ!#@m@!t+$vO1S3w!#@J03q!yn%x!#@J-IQ3^!sL$TO1S3y!#4l1!zH&zeQ!yR%{!yMF7!yM-S3|!sN<4!y$%}!$68&3~!sQ<1!sy%!yP;2!$9j$O2S40!yQ041O3S42O3S43!yQ&B1on10112B01021112301!}p$Bi2C2x!$,J$Cf0O1!$7CC3l!u]'44!s?1m!{u740!u9&S45Q1YO3S46O3S47!$6w'!{07aO3S48!zz'lO2S49!s4+!zo,6!y%C49!z8348!#XI2aQ3O!sI$>O1S4:!#Fy1!#:i$4;eQ3j!xv4!xW+!x5+45Q!}q$4<O3S4=!wF$!}kA!wy$>!uS'kO2S4?!s4+!ua,4!uaD?!ua4>!ua3IQ3M!sI$=O1S4@!ua2!{^%4A!{^%!{Y3!$>:'V!ua,!z%%BO3S4C!ua$!y|;!z<=D2x!$4;$D!z<'!$@,?3m!z<+D!y~4!|a%4EQ1WO3S4FO!$?XE!{'+4EQ1ZO3S4G!zX7bQ37Q38Q1m!w+3!#M3$eQ3k!y3;4EQ3oO3S4H!x}<3qQ3u!s}$s!#6%3q!t-&{!wX;4EQ!~M%I!wJ@!~BO}!#;H04EQ!}l%J!v:7aQ35!v:$l!v:4a!u2&j!u2?!|9$K!|9=IQ33!t-$k!t-4I!t-&i!t-2!y3+4EQ!z^%L!z^X!zv=E2x4!t|$E!vp'!$I5?40!zv+MQ!$H^H4MQ!$G[H4MQ!$FF,!#fS/!#eZ?!#d=Ah!#FJ-i2F2z4!s2$Fi2G2H!s2%G!s+$!#e0I!#G=-F!se/f0O5Q3BQ!#bc54N!#bc@!#aFAt!tG/S4O!tJ5!#b0H!u1BGQ!#_cS!#^@A~!u/1P!u/7!#_&F!u/BKQ!#\]T4Q!w`%R!#DH?4S!#DHDPeQ!#\B2!#[b?!#ZE4!x@9!#ZlF!v7BXQ!#XGS!#V|4!w}9!#WKF!tlB\Q!#T~T4T!wWE_eQ!#Tc2!#TD@!#Ry4!uj9!#SHF!ujBeQ!#P{UgeQ3h!#I>%4U!#@c34MQ!#Mu%!#9o4^Q3qQ!#KO34NQ!{_AQ3weQ!#K424TQ3yeQ!#Jq&!tT5!#Hx%!#=Q_4MQ!#G|5^Q1aQ4SQ4:eQ4;eQ4U!tL6!#E~:^!u3$QQ4@eQ!#DF&!sc4!#D$X!t;$!#CzB4MQ!#CLIMQ!#C>5!#3XV!#955!zK&i2H2z3!s2$Hi2I2H!s2%I!{J'!#3|F!{>/H!se/!#3|m!#9>5!tE&S4V!tH5!#4?H!u/B!#4?WW!#4?~!#4?+!uj8!#4?F!ujB!#4?b!|Y6!#J?:!#3K$W!#3K/!sc4I!#3Ih!#IY4!w=X!zD6!vb&i2J2z2!s2$Ji2K2H!s2%K!waO!wU/J!se/!wai!v34!#Kd33i!sJ4!#K$p!s>;g00X>Q16!tJ$8O2!$e2$XZ!s6'g00Y7O4g00ZIO6o").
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
    ltac2:(KReplay.run1z (kr_t_ZdInitFailP ()) [] "#%j;p%1p%2p%3p%4p%5p'2g000NS10g005RS11g000nS12Q!s1$62S13g007;S14O2S15O2S16O1Q!sX$[`S17O1p,2obg00=>S18Q11Q15!sF%7Yg008<g008ZS19Q!s%$g009?S1:O1O1S1;O1!s$%S1<O2S1=O1S1>Q18Q1=g00?8S1?!s4$7O1g00\nS1@g001LS1AQ16Q!s+$g00^<S1Bf0g009dS1Cp,1ng00:AS1DQ1;O1S1EO2S1Fp,2rBO3!s^%Q1Bp,2ohQ!sW%Q1Dg00:_Q!tk'GO2S1Hp,2rH!sY2p!sY,!uL$!sW&IO2S1Jp,2rW!sW2w!sW/:O1O2S1K!sO&g00;DS1L!u@%_KS1MQ12Q15g00;dS1Np,1nO1Q1MQ13Q14p,2q0p,2r1O4O4g00<BS1OQ16O1O3S1PO3S1QO3S1RO3S1SO3f3!t\&7!s+%g00_kS1Tf!sl$BO2!sC'T!v,$!ug%!s;1p!tz%!s;1w!s;+L!xe'!y<$U!ty$5Q14!u&4A0O4!u1&S1VQ1OQ1U!u,%WO3S1XO3S1YO3S1ZO3f2O3Q!ut'!vE$=`S1[Q1UQ1VO2S1\O3f0Q1=!tK'<Q!yC,Q1@Q!y9-Q1BQ1[Q1=f0O2S1]Q!xy-SO3f5!v@1Q1TQ1]!v<+ZO3f4!t[0Q!tK'5!tK$3!ub$!tNG!v9'<f1f0O!vM$^!t[39!t[6^!t[08!t[5i201lpB1120f0!t`+!{F&!|`&!tnO!x%+f4f3O4S1_f2!t~%`Q!|V5f0Q!|8-!z7$aO3f>!u@6`!z33!zE%!z0$!xi$bO3f=!w49!xYP!uA66f5O4S1cf4!uA%d!uA,S1e!sf-]!uE4fO3f@!uE6d!uE&S1g!yR3!uI,hO3f?!yWr!uL,:f9O4f8!uI%i!wd6Q1^!uF4jO3fD!uF6i!we3!z:&!uC,kO3fC!uC5!z:8p!z:b?f>O4S1lf=!uT%m!ww/n!sf-`!uW,S1o!s?+f0Q!#77,QO3S1pO3S1qO3fI!ut6m!x<+r!s<-`!uw&S1s!s<+!zt%WO2S1tQ!#4g$uO3S1vO3fH!z|yAf@O4f?!v$%w!xV8dQ!#:O4!{4$!u{2xO3S1yO3fK!u{6w!xq5dp!#8c1!{I&!uv$z!uv&{O3S1|O3fJ!{Q|EfDO4fC!uy%}!uy8i!uy8^!uy4~O3S20O3fO!uy6}!uy5i!uy5^!uy'21!uy%22O3S23O3fN!|/Jw!|/bJfIO4S24fH!v2$25!v28m!v28`Q!#@;4f0Q!#@#'Q1PO3S26O3S27O3S28O3fT!vL525!vL5m!vL5`p!#?&0tQ1WO3S29O3S2:O3S2;O3fSO!|JxLfKO4fJ!vC%<!vC8w!vC8d!vC6!|`$!vD2=O3S2>O3S2?O3fV!vD6<!vD5w!vD5d!vD2z!vD&@O3S2AO3S2BO3fUO!|p{PfOO4fN!vG%C!vG8}!vG8i!vG8^!vG4DO3S2EO3S2FO3fZ!vG6C!vG5}!vG5i!vG121!vG&GO3S2HO3S2IO3fYO!}>Eg0000S2Jg00S\S2Kg00T<S2LQ2K!vb/2K!#KP,a;S2MQ1NQ1FO1S2N!t3,2S2O!v|$7!v|'!#G,+fTfS!#G#$B!w#%P!s|-Q!sw&HO1S2Q!sw0R!sw<IfHO4S2S!v>%!sz$T!sz6JO1S2U!sz0V!sz<>f=O4S2W!w#%!sz$X!sz6KO1S2Y!sz0Z!sz<3f2O4S2[!sz-\!sz-f0!s`'VO2S2]Q1@f^f]!x%-n010!s#$20000!s4>1!s4?!#GQ%11bpB0121Q2JQ!x_$aXS2^!x_<f0Q!wq2RQ!w-2VQ!vC2ZQ2\Q2]!tx1S2_!s73`!t~D!ty/Q!ttBTQ!sw3!si-S2a!slIXQ!tv3!sl0b!slI!uu5!sl0cg00F?S2d!se+1\O2S2eQ2Zg00b8S2fQ1?!t7$ZQ2^O3S2gg00W2S2h!tD$2Q!z>/3S2iO1S2jpB1!vx$kQ2jQ2g!s5'lg00bSS2mQ!zt2nQ2ig00?oS2oQ1Kp!#V;$@LS2pQ2i!t8$4g00A3S2qg00APS2rQ1KO2S2sQ2qQ2r!sr$2S2tO3S2ug00AnS2vQ12!{j$?Q12O1g00BSS2w!sv%O1!sD$2g00C1!s9%Q2wf1O1Q2wf0!#4[$?Q12f1f0O3g00CN!s1$2O3i221y!vd$2i231x!s1$3S2x!uO$4!ta%f0O2!s?'y!}c$g00CoS2z!tb$!th%4!~#$4f0!sP%Q2wQ2y!s@'!um&DTS2{!sW%g00E7Q1N!tn$!t6&Q2{!sW%g00E[S2|!#R5$O3f0Q2d!t]+!sM+Q2|Q2r!sI$2g00FYS2}!sO<1D!t9%O2O2i241p!tv$4f0O1Q!s]=g00G>!s_,!sZ,i251zn0112500030010124!s'$!vI'~Q1KQ1K!t%&1KO2O<!yC+Q2y!s/%S30Q!vgF2~p,1np,1n!sv%!y=%O<S31O<f0O4S32Q!yF$G\S33!y_,34g00>^S35g00H>S36g00HYS37!sJ+!yJ't!s5$3O2Q!sK$I5S38!t@%r!sK-Q2rO3O2O2S39Q2tQ14Q!t>$!{,%3:Q35Q36Q!t-$!s:$!s`'sQ1K!t+&Q38!v8$!s~-s!s~-;!sS$!v&%Og00IQS3<O1Q10Q3<!z<$J=Q14f1O2S3=g00J[S3>!{q$g00K9S3?g00K]S3@!s;'LHS3Ag00LgS3BQ3Bg00MGS3Cg00MgS3DQ!sQ&Q3AQ!sG$Q!sB$NKS3E!zP%O6S3F!ty$rO2S3Gg00OYS3Hg00P@!ty$:O2S3IO4g00PcS3JO7S3Kg00QCS3LQ3BO1Q!t79Q!t2$Q3GQ!su$QeS3M!s7$IQ!tA%!#`y'O3S3NO4Q3JO7O8g00RH!sw,CO2S3Og00Rjf0f2Q2dQ2KQ2L!w'%!#?s$\f0f2O2Q2LO3dg00UH!uI%f1O3O4S3Pi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zk$9!u'$8!#39%S3Q!s3%Q1Cf1!u:-2!#6E$pB1129f0!{?%2N!sY$Ri2:7__arith!t0$:S3Si2;2z6!s5$;i2<2H!s2%<i2=2z5!s2$=i2>2H!s2%>i2?2E0!s2$?Q!{~$Q34Q!zm,:Q!yy1Q!yt/Q3=Q!yc&Q3?!wu9KQ!x?+KO8Q3OQ3P!vO%!vC%!v:%!v2-!v$&f1!us1Q3R!u['T!uU%!uO%!uI%!uC%!u=%f0O5!|9&!#9M$O3S3Up-0!u8Z!zF@Ng00UgS3VQ3I!z'&!ug'g00VN!sb7f3O6S3W!v+Ci2@4__p!yF%@!u6'!uN%Cf0!y<,f0O3f!vK0!s+$@f0g00?Rp,1nf1O3S3X!v`'Yi2A1E!s4$A!t,$AQ2jeO4O6S3ZQ2VQ!#>B+V!#>B$3[Q!#>=+!#FQ,3S3\O1S3]!#>-%3^Q3]Q3[!s5'_Q2m!sW02S3`Q3\Q2oQ1J!#61$pQ3\!#52&q!{k$JO2S3aQ2tO3S3bQ!#=k2Q!#=f,2xQ2UQ2yQ1JO1!#8mHQ1JQ1J!#9c&J!#9c030Q!#8v+cQ3b!{v13!tn,d!#7e0J!#7G'3aQ1J!#7e-J!#7e-3a!#7e,e!sS$!|jf!#6'CQ!#5~2I!#5y$f!#5y'!}RM!#4T%I!#4O2!}Z-g!}ZAQ!vy6dQ!v,+!~AOJ!~A'h!~AzfQ!~<7Q!}wE!}o<I!}j=Q!}[,i!s/$!}V'3]eO4S3jO6S3kQ2R!}Y-R!}Y&l!}Y-Q!}Y0mO1S3n!}J'oQ3nQ3l!s5'p!}Y$!#RY/3qQ3m!}Y$H!}Y+m!}Y1HO2S3r!}Y&s!}YDQ!}Y$H!}YMHQ1H!}Y'H!}Y>tQ3s!}Y7!tn$u!}Y1H!};,!s4$!}Y-H!}Y0r!}Y-v!sS$!}Y~!}Y=G!}Y%w!}Y]G!}Y>x!|rAQ!vy6uQ!v,+!}YOH!}Y'y!}Yzw!}YtG!}YHz!s/$!}Y+n!}Y${O6Q2O!}V-O!}V&|!}V-N!}V0}O1S3~!t9%Q3~Q3|!s2&2m!sQ02Q3}!}M$F!}M+}!}M1FO2S40!}M%41!}MDN!}M$F!}MMFQ1F!}M'F!}M=42Q41!}M7!tn$3!}M1F!}/+40Q1F!}M/F!}M/40!}M,4!sS%!}M~!}M=E!}M$45!}M]E!}M<!|cAQ!vv543Q!v&+!}JO!yX$O3!}Gy45!}GtE!}GF!s+$!}D+~eO4S46O6!#di$!zd&!#;+,47g00c4!s9,1S48O6!tE$!#^Z&!#l0KSfRO4fQO4O2S49!#l07!s`:HfGO4fF!s`%:!#lT7!s`:=f<O4f;!s`%;!#lx7!s`:2f1O4!$/1%4<!#mD24=O3S4>O3S4?O3f]!#mD449!#mD34:!#mD34;!#mD01TQ4<!s9+WO3S4@O3S4AO3S4BO3f\!#mN4ei2B2b!#Ls$Bi2C2a!s2%Ci2D2q!s2%D!#`2$n2001124010121!s%$5!sF$4!sF9412!#57$!#]q%!#e4$!#n?<Q!#my42!#mm,4C!sR0!#mT4l!#mE+4D!sR0!#m+4_!#ky+4E!#f`1]Q1@fTfS!vI-!#iU14F!#kqL!#icR!u]4!uB44E!#kH44G!t`?!tRTDQ!sw3!#i[-4H!slIE!#jI?4IQ2eQ2VQ3jO6S4JQ2RQ!#=s&46O6Q47Q!#36S2SfG!xD%K!$/{,4L!sW=Wf<!sW%M!$0;,4N!sW=[f1!sW%O!~p73LQ1=O1S4P!~T4QO3S4RO3S4S!#~Q&!~T2K!~T&S4T!s<-M!~W&S4U!s<-O!~Z5P!s9&S4V!~]&!s'$XO3S4YO3fR!~]8E1on10112E01021!}x%pB212Ei2F2b!#h9$Fi2G2a!s2%Gi2H2q!s2%H!~zg!$+bf@f?O4S4Zf>!wd%[!xn/\!sfE5f4O4S4]f3!sf%^!#8x64P!xb,S4_Q26O3S4`O3S4a!$2A&!xB2[!xB+b!s<-!$94+!s9$4VQ29O3S4cO3S4d!$7-&!wr1!$+`fBfAO4f@!uY%e!vA/f!scE7f6O4f5!sc%g!v>44_Q2=O3S4hO3S4iO3fL!v-6e!v-+j!s<-g!v-5@O3S4kO3S4l!$79&!v-5!$+JeFfEO4fD!uL%!$<9-4n!scE;f:O4f9!sc%o!v18DO3S4pO3S4qO3fP!v16!$<N'4!$<N,4o!v15GO3S4sO3S4t!$7I&!v11!$+43!#<dH!#9jBZQ2\Q!#;;2S4u!#;>~!tR$_!#:tq!#~?>4vQ3Z!#9{U!#9S'!#9''4_Q!#Ci$wO3S4x!#8;5!#8-'!#7y'4VQ!#C3$yO3S4z!#7T9!ty$B!s+$C!s+$!#By~!#By@4Zp!#By+{!x&2!sR3!$Ip%!sR$|!w\1!#BM$JfI!#BM=}!xup!t{34|!#@63!y<<!t0I|!#A/@~Q2e!#@|V!#4>'o!z#-QO3S50O3S51!$I56!#3X's!z#-WO3S52O3S53!$Hg8e!#>P:!#>h<I2b!uW%Ii2J2a!s2%Ji2K2q!s2%K!#>hj!$MUJ4!$VB,S54!s?-P!#Cq,55Q1pO3S56!$QE&!#7D1!$Vc&S5!s</P!#7D%S58Q1uO3S59!$U1&!#=L\4g!#R7355Q1xO3S5:O3fA!tm6gp!#P8/58Q1{O3S5;!$TI&!#;{_4o!t`8~O3S5<O3fE!t`6o!t`42!z&$=!$Sc&!#:RA!#D<K!#C]'55Q27O3S5>!#Bc5!#BV'58Q2:O3S5?!#B>a!#Ab'55Q2>O3S5@!#@{5!#@n'58Q2AO3S5A!#@Vd!#?z'55Q2EO3S5B!#?;5!#?-'58Q2!{K$C!#>n~VQ2XQ!#>L2S5D!#>Od!$=L<Q3k!#=:V55Q4!wx$E!#=+>58Q4!wx$F!#<v~!#<vY!#:^1VQ4EQ!#;h2S5G!#;kc!#UX=Q4J!#:VV55Q4RO3S5H!#:H>58Q4XO3S5I!#::Q!tj$F!s+$G!s+$!#QR~!#QR5e!u]-`O3S5J!$dL6g!u]-cO3S5K!$d5<!#OTb8f7O4f6O4O2S5L!#7p64hO3S5MO3fB!tw3TQ5L!#7p34kO3S5N!#:&&!#NOw<f;O4f:!u+%O!u+8pO3S5PO3fF!u+6O!u+5sO3S5Q!#:N&!#5Zh!}=1!#M9$!}=4R!#F&d!#Ky<Q3Z!}=[wO3S5S!}=CyO3S5T!}=:!#5Z~!#5ZB!#fM2c!#KR+5U!va1!#J~$@f?!#J~<5V!#If`5U!#If>Q2e!wlN!#E~'55Q!#IM$W!#En5!#Ea'58Q!#I?$X!#ET8!#I?S!#IW<L2b!$J/$Li2M2a!s2%Mi2N2q!s2%N!#6mj!$wBJ4P!#IW-YQ1a!$z1&!~p1!#H{$BO2S5ZQ1b!$~:&!#6nY5YQ1fO3f6!wZ3ZQ1h!${|&!#5o\5YQ1jO3f:!t,6k!${N&!#GhE!#M<G5YQ1q!yv7ZQ1v!#L>a5YQ1y!#K{55ZQ1|!#Kcd5YQ20!#KH55ZQ23!#K0r5YQ28!#Jz55ZQ2;!#Jla5YQ2?!#J^55ZQ2B!#JPd5YQ2F!#JB55ZQ2I!#J4mRQ2TQ!#IjH!$_V-!$^t-cQ2eQ2ZQ2fQ2kQ2lQ2nQ2iQ!$\n'!$LoA3S!$&q-i2O2z4!s2$Oi2P2H!s2%!$%P$!$MbB!$'p%!$'d-O!se/f0O5Q3UQ3Y!s6$!$Hs25[!$Hs%3^Q3_Q!$Gx2!$B;Ag!tJA!$BzH!u1BhQ!$@N75\O6!$@K%3oQ3pQ!$?P2!$9kAx!u1C!$:RF!u1ByQ!$7~75]!#<NHYQ4?!#Ob55ZQ4B!#OT~!#OTWRQ4DQ!#O2G!#}&-!#|H'!x='!v:N!#DB65ZQ4Y!#NK~!#NKt5YQ4a!#N=55ZQ4d!#N/a5YQ4i!#MH55ZQ4l!#M0d5YQ4q!#LI55ZQ4t!#L1m!yr%!#KgF4vQ5[!y^Rx!y^:z!#Jl~!#JlWRQ4|Q!#IyG!#l#'!u~M51!#B<853!#H~i!tr$I!s+$J!s+$!#k,~!#k,45YQ56!%Cq55ZQ59!%Cg<!|vK5:O3f7!t&6;!#HO&!|v`5<O3f;!t,6=!#HO&!#Dom5>!#4>85?!#4>d5@!#4>85A!#4>g5B!#4>85C!#4>mVQ2X!#4>H!#Dcu!#?N%i2Q2z3!s2$Qi2R2H!s2%R!#@M&!#DcF!#@A-Q!se/!#Dc@!#D`d!tG<!#D`H!u-B!#D`:^!#5aKE!#8a85F!#8a~!#8aWVQ4E!#8aI!#BI'!u~MH!#8a9I!#8aQ!tZ$!#BA~!#BAC5J!#XV85K!#XV<!#5%KM!%TA&!t&2N!#8a&!#5%`PO3f<!t,6Q!#8a&!#5%eZQ2\!y^I!#4ui!}n&i2S2z2!s2$Si2T2H!s2%T!~m'!#4uF!~a/S!se/!#4uA!{jIS!{j:T!{j:!~j~!~j@!#gg'6f5!tc-!#fk?!uxIW!#Al9X!#Al8!#fGk!s>;!t}7g00Y7f1!tt'g00cVf0!tk6i2U1L!ux$Ui2V2bl!s2$Vo").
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
