(*         (Part D, ZD_P_SMALLS,           ): the P twin of                  (                          +               the image's modules and names, the relro bounds of                 ). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER C, helpers for the assembly (ZdInit2U).
   - [di_rest] / [di_log_cons]: the log as the state's event, then the rest.
   - [pv_heap]: a range inside a heap block lies outside the image (so apart from hook_X) and below ATOP.
   - [keep_lib]:          's statics, errno, the auxv and the heap survive writes that are each above ATOP (and below
     the auxv base) or inside a heap block.
   - [zs_msg0_msg]: strm->msg after deflateInit2_'s `strm->msg = Z_NULL`. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiCopyWalkPLem ZiEndWalkP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdInitHookP ZdInitModelP ZdInitRawP ZdInitRepP ZdFrameP ZdEndWalkP ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.   (* image free: oZF, de_d, de_lb, de_slot, de_rc (qualified only) *)
Import ListNotations.
(*      (             ): qualified ArmStmtP.x written D17b.DP.Tr2.ArmStmtP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the log after the state's event *)
Definition di_rest (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [ZdInitHookP.zev_of (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n) ws 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n) ws 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n) hs 2;
   ZdInitHookP.zev_of (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n) lbs 4]
  ++ (if ZdInitModelP.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk4 n)) (ZdInitModelP.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk3 n)) (ZdInitModelP.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk2 n)) (ZdInitModelP.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelP.ob (bit (ZdInitModelP.tk1 n)) (ZdInitModelP.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_cons : forall bit n ws hs lbs,
  ZdInitModelP.di_log bit n ws hs lbs
  = ZdInitHookP.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_rest bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelP.di_log, di_rest. destruct (bit n); reflexivity. Qed.

Lemma hook_X_img' : forall a, HookP.hook_X a -> AddrP.img_lo <= a < AddrP.img_hi.
Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section L.
  Context {rc : runConstT}.

  (** a range inside a heap block: outside the image, below ATOP *)
  Lemma pv_heap : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ HookP.hook_X a) /\ A + n <= ATOP /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** r9 (ZdStmtDP r9,             's ZC placement ruling): a range in a heap block OR in the caller's frame
      [SP, ab) with ATOP <= SP: apart from hook_X, below ATOP or at SP and above, and outside the image *)
  Lemma pv_place : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ HookP.hook_X a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrP.img_lo \/ AddrP.img_hi <= A) /\ A + n <= ab.
  Proof.
    intros st LB m A n SP ab HP AS SB N0 [H|(F1 & F2)].
    - destruct (pv_heap st LB m A n HP H N0) as (X & Y & Z). split; [exact X|]. split; [left; exact Y|].
      split; [exact Z| lia].
    - pose proof (@ATOP_lo rc) as AL. split; [|split; [right; exact F1| split; [right; lia| exact F2]]].
      intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** what a write that is above ATOP (below the auxv base) or inside a heap block leaves of the library's state *)
  Definition lib_ok (LB : list block) (ab : Z) (iv : Z * Z) : Prop :=
    (ATOP <= fst iv /\ snd iv <= ab) \/ (exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b).

  Lemma keep_lib : forall st LB (m m' : mem) (d : DS) errv ab W,
    RHEAP st LB m -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch W m m' -> wmono psegs m m' -> Forall (lib_ok LB ab) W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ RHEAP st LB m'.
  Proof.
    intros st LB m m' d errv ab W HP AEF ERR AUX MU WM FW.
    pose proof (@ATOP_lo rc) as AL.
    (* every write lies outside the image *)
    assert (OUT : Forall (fun iv : Z * Z => snd iv <= ab /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv)) W).
    { eapply Forall_impl; [| exact FW]. intros [lo hi] [(H1 & H2)|(b & Hb & B1 & B2)]; cbn [fst snd] in *.
      - split; [lia| right; lia].
      - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
        pose proof AUX as (av & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    assert (D : forall a k, AddrP.img_lo <= a -> a + k <= AddrP.img_hi -> disjoint_from W a k).
    { intros a k Ha Hk. eapply MallocTree.Forall_disjoint_from; [exact OUT|]. intros lo hi (_ & H). cbn [fst snd] in H. lia. }
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    split; [|split; [|split]].
    - unfold aef_cells. unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply D; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply D; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply D; cbn; lia]|].
      exists rest. split; [exact RL|].
      (*     speed (mirrors            's ZdInitLibU edit): EXT is one CB 4096: unfold the size only (a full cbn computed
         4096 + 0 in unary nat) *)
      eapply rw_cells_transport;
        [exact EXT| exact MU| exact WM| apply D; [lia | cbn [cells_size csize]; rewrite ?Nat.add_0_r; lia]].
    - eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply D; unfold RERRNO; cbn; lia].
    - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact OUT]. intros [lo hi] (H1 & H2); cbn [fst snd] in *. split; [exact H1|].
      unfold RAUXV_CELL. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact FW]. intros [lo hi] [(H1 & H2)|(b & Hb & B1 & B2)]; cbn [fst snd] in *.
      + left. cbn [fst]. lia.
      + right; right. exists b. cbn [fst snd]. split; [exact Hb| lia].
  Qed.
End L.

Lemma nodup_prefix_pick : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l2 -> List.NoDup (l1 ++ [x]).
Proof.
  induction l1 as [|a l1 IH]; intros l2 x ND Hx; cbn [app] in *.
  - constructor; [intros []| constructor].
  - apply List.NoDup_cons_iff in ND as [NI ND]. constructor.
    + intros H. apply in_app_or in H as [H|[<-|[]]]; apply NI; apply in_or_app; [left; exact H| right; exact Hx].
    + exact (IH l2 x ND Hx).
Qed.

Lemma nodup_app_disj : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND Hx Hx2; [destruct Hx|].
  cbn [app] in ND. apply List.NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct Hx as [<-|Hx]; [apply NI; apply in_or_app; right; exact Hx2| exact (IH _ _ ND Hx Hx2)].
Qed.

Section F.
  Context {rc : runConstT}.

  (** writes into the stack below SP or into fresh blocks keep every client byte of the old heap outside X *)
  Lemma rpres_fresh : forall st L' LB (m1 m2 : mem) SP lo (X : Z -> Prop) W,
    RHEAP st (L' ++ LB) m1 -> munch W m1 m2 -> wmono psegs m1 m2 -> ATOP <= lo -> lo <= SP ->
    Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> X a) \/ (lo <= fst iv /\ snd iv <= SP)
                              \/ (exists b, In b L' /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)) W ->
    rpres LB SP X m1 m2.
  Proof.
    intros st L' LB m1 m2 SP lo X W HP MU WM AL LS FW.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply (ZiCopyWalkPLem.rpres_of_munch' LB SP X W m1 m2); [exact MU| exact WM|]. clear MU WM.
    intros a Ha HC NX. induction FW as [|[lo' hi'] W HI FW IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    destruct HI as [H|[(H1 & H2)|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
    - intros Ha'. exact (NX (H a Ha')).
    - intros Ha'. destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b' HP ltac:(apply in_or_app; right; exact Hb'))
        as (R1 & R2 & R3 & R4 & R5).
      lia.
    - intros Ha'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP ltac:(apply in_or_app; left; exact Hb))
        as (R1 & R2 & R3 & R4 & R5).
      destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      assert (NE : blk_id b <> blk_id b').
      { intros E. apply (nodup_app_disj _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. apply in_map. exact Hb'. }
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; exact Hb') NE) as [D|D]; lia.
  Qed.
End F.

(** an 8-byte relro datum, untouched since the image (prelro_cells0) *)
Lemma ro_C8_pristine : forall (m : mem) a v, D17b.DP.Tr2.ArmStmtP.prelro_cells0 m -> image_bytes psegs a 8 = Some (le8 v) ->
  DP.RDriver_iface.PRELRO_LO <= a -> a + 8 <= DP.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. pose proof (P_zmisc.ro_CB_pristine m a 8 (le8 v) U I L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

(** the same from the image's bytes as computed (their well-formedness proofs differ from le8's, their values not) *)
Lemma bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma ro_C8_pristine' : forall (m : mem) a v, D17b.DP.Tr2.ArmStmtP.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegs a 8) = Some (map bv_unsigned (le8 v)) ->
  DP.RDriver_iface.PRELRO_LO <= a -> a + 8 <= DP.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegs a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. apply ro_C8_pristine; [exact U| rewrite E; f_equal; apply bytes_eq_unsigned; exact I| exact L| exact H].
Qed.

(** strm->msg after `strm->msg = Z_NULL` *)
Lemma zs_msg0_msg : forall (m : mem) pv, rw_cells psegs m pv ZdInitRawP.zs_msg0 -> 0 <= pv ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size ZdInitRawP.zs_msg0)) with 112 in W.
    eapply ZdFrameP.wr_at_sub; [exact W | lia | lia | lia].
Qed.

(** an array zalloc's outcome: denied, or the heap block (q, A) and the grant's bytes *)
Definition isnone {A} (o : option A) : bool := match o with None => true | Some _ => false end.
Definition oval (o : option (bptr * Z * list byte)) : Z := match o with None => 0 | Some (_, A, _) => A + HOOK_HDR end.
Definition oblkI (o : option (bptr * Z * list byte)) (req : Z) : list block :=
  match o with None => [] | Some (q, A, _) => [(q, A, req)] end.
Definition obody (m : mem) (o : option (bptr * Z * list byte)) (k : nat) : Prop :=
  match o with None => True | Some (_, A, b) => rw_cells psegs m (A + HOOK_HDR) [CB k b] /\ length b = k end.
(** an outcome's bytes across a write set that misses them *)
Lemma obody_tr : forall (m m' : mem) o k W, obody m o k -> munch W m m' -> wmono psegs m m' ->
  (forall q A b, o = Some (q, A, b) -> disjoint_from W (A + HOOK_HDR) (Z.of_nat k)) -> obody m' o k.
Proof.
  intros m m' [[[q A] b]|] k W H MU WM D; cbn [obody] in *; [|exact I].
  destruct H as [H L]. split; [|exact L].
  eapply rw_cells_transport; [exact H| exact MU| exact WM|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
  exact (D q A b eq_refl).
Qed.

Section O.
  Context {rc : runConstT}.

  (** an outcome's bytes across a hook call (its block is a heap block of the call's list) *)
  Lemma obody_rp : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP HookP.hook_X m m' -> obody m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ HOOK_HDR + Z.of_nat k <= req) -> obody m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in *. unfold HOOK_HDR in *.
    eapply rpres_rw_cells; [exact RP| exact H| |].
    - right; right. exists (q, A, req). cbn [blk_addr blk_size fst snd cells_size csize]. rewrite Nat.add_0_r.
      split; [exact IN| lia].
    - cbn [cells_size csize]. rewrite Nat.add_0_r. intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.
  (** read-only cells of client addresses across an rpres *)
  Lemma rpres_ro_cells : forall LB SP (X : Z -> Prop) (m m' : mem) A cs,
    rpres LB SP X m m' -> ro_cells psegs m A cs -> rclient_range LB SP A (Z.of_nat (cells_size cs)) ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ X a) -> ro_cells psegs m' A cs.
  Proof.
    intros LB SP X m m' A cs HP [Hwf HB] HR NX. split; [exact Hwf|].
    eapply rpres_bytes_at; [exact HP| exact HB| rewrite cells_bytes_length by assumption; exact HR|].
    rewrite cells_bytes_length by assumption. exact NX.
  Qed.

  (** an outcome's bytes across writes inside another block of the heap (the outcome's block in the list's prefix) *)
  Lemma obody_tr_pre : forall st P b rest (m m' : mem) o k req W,
    RHEAP st (P ++ b :: rest) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody m' o k.
  Proof.
    intros st P b rest m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; left; reflexivity) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D;
      (eapply MallocTree.Forall_disjoint_from; [exact FW|]); intros lo hi (H1 & H2); cbn [fst snd] in H1, H2;
      unfold HOOK_HDR in *; lia.
  Qed.

  (** an outcome's bytes across writes each inside some block of the list's other part *)
  Lemma obody_tr_split : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) W ->
    obody m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** r9: the same when a write may also lie at or above ATOP (the z_stream in the caller's frame) *)
  Lemma obody_tr_split' : forall st P R (m m' : mem) o k req W,
    RHEAP st (P ++ R) m -> obody m o k -> munch W m m' -> wmono psegs m m' ->
    (forall q A bb, o = Some (q, A, bb) -> In (q, A, req) P /\ HOOK_HDR + Z.of_nat k <= req) ->
    Forall (fun iv : Z * Z => (exists b, In b R /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b)
                              \/ ATOP <= fst iv) W ->
    obody m' o k.
  Proof.
    intros st P R m m' o k req W HP OB MU WM HO FW.
    eapply obody_tr; [exact OB| exact MU| exact WM|].
    intros q A bb E. destruct (HO q A bb E) as (IN & SZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|unfold HOOK_HDR in *; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** ranges inside distinct heap blocks are pairwise apart (ZdRepP.all_apart) *)
  Lemma apart_head : forall st L (m : mem) a k b xs bs,
    RHEAP st L m -> In b L -> blk_addr b <= a -> a + k <= blk_addr b + blk_size b ->
    (forall b', In b' bs -> In b' L) -> ~ In (blk_id b) (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    Forall (fun bk : Z * Z => a + k <= fst bk \/ fst bk + snd bk <= a) xs.
  Proof.
    intros st L m a k b xs bs HP IB H1 H2 IN NI F2. revert IN NI.
    induction F2 as [|[a' k'] b' xs bs Hy F2 IH]; intros IN NI; constructor.
    - cbn [fst snd] in Hy |- *.
      assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; left; reflexivity).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IB (IN b' (or_introl eq_refl)) NE) as [D|D]; lia.
    - apply IH; [intros b'' Hb''; apply IN; right; exact Hb''| intros H; apply NI; right; exact H].
  Qed.

  Lemma all_apart_blocks : forall st L (m : mem) (xs : list (Z * Z)) (bs : list block),
    RHEAP st L m -> (forall b, In b bs -> In b L) -> List.NoDup (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    ZdRepP.all_apart xs.
  Proof.
    intros st L m xs bs HP IN ND F2. revert IN ND.
    induction F2 as [|[a k] b xs bs Hx F2 IH]; intros IN ND; cbn [ZdRepP.all_apart]; [exact I|].
    cbn [map] in ND. apply List.NoDup_cons_iff in ND as [NI ND]. cbn [fst snd] in Hx.
    split.
    - eapply apart_head; [exact HP| apply IN; left; reflexivity| exact (proj1 Hx)| exact (proj2 Hx)| | exact NI| exact F2].
      intros b' Hb'. apply IN. right. exact Hb'.
    - apply IH; [intros b' Hb'; apply IN; right; exact Hb'| exact ND].
  Qed.

  (** an outcome is denied (pointer 0) or a heap block of the list (pointer 32 past its base, below ATOP) *)
  Lemma oval_cases : forall st L (m : mem) o req, RHEAP st L m -> (forall q A b, o = Some (q, A, b) -> In (q, A, req) L) ->
    (isnone o = true /\ oval o = 0) \/ (isnone o = false /\ HOOK_HDR < oval o /\ oval o - HOOK_HDR + req <= ATOP).
  Proof.
    intros st L m [[[q A] b]|] req HP HI; [right| left; split; reflexivity].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval] in *. split; [reflexivity| lia].
  Qed.
End O.

(** one 8- / 4-byte cell of a cell list, as its own cell list *)
Lemma sub_C8 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 8 <= sz ->
  rw_cells psegs m (A + o) [C8 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepP.cell_rw8.
  - eapply ZdInitRepP.st_C8; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameP.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma sub_C4 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 4 <= sz ->
  rw_cells psegs m (A + o) [C4 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepP.cell_rw4.
  - eapply ZdInitRepP.st_C4; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameP.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma di_s5_size : forall b pv st wr wb9 ml W P H B,
  Z.of_nat (cells_size (ZdInitRawP.di_s5 b pv st wr wb9 ml W P H B)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

(** the z_stream after the failure tail's msg store: strm->msg, and the four cells deflateEnd reads *)
Lemma zs_fail_parts : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawP.zs_fail S) ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 AddrP.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkP.zs4_cells S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook 0).
Proof.
  intros m pv S H. unfold ZdInitRawP.zs_fail in H. rewrite !ZiCopyWalkPLem.rw_cells_cons2 in H.
  cbn [csize] in H. change (Z.of_nat 48) with 48 in H. change (Z.of_nat 8) with 8 in H.
  destruct H as (_ & H48 & H56 & H64 & H72 & H80 & _).
  replace (pv + 48 + 8 + 8) with (pv + 64) in H64 by lia. replace (pv + 48 + 8 + 8 + 8) with (pv + 72) in H72 by lia.
  replace (pv + 48 + 8 + 8 + 8 + 8) with (pv + 80) in H80 by lia.
  replace (pv + 48 + 8) with (pv + 56) in H56 by lia.
  split; [exact H48|]. unfold ZiEndWalkP.zs4_cells. rewrite !ZiCopyWalkPLem.rw_cells_cons2.
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
  replace (pv + 72 + 8) with (pv + 80) by lia.
  split; [exact H56|]. split; [exact H64|]. split; [exact H72| exact H80].
Qed.

(** the replay's table after the outcome at tick i *)
Definition dgo (d : DS) (i : Z) (o : option (bptr * Z * list byte)) (req : Z) : DS :=
  match o with None => d | Some (q, _, _) => ZdInitHookP.d_grant d i q req end.
