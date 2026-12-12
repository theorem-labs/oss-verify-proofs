(*              (Part D,           ): deflateInit2_ LAYER C, helpers for the assembly (ZdInit2U).
   - [di_rest] / [di_log_cons]: the log as the state's event, then the rest.
   - [pv_heap]: a range inside a heap block lies outside the image (so apart from hook_X) and below ATOP.
   - [keep_lib]:          's statics, errno, the auxv and the heap survive writes that are each above ATOP (and below
     the auxv base) or inside a heap block.
   - [zs_msg0_msg]: strm->msg after deflateInit2_'s `strm->msg = Z_NULL`. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiCopyWalkULem ZiEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.   (* D17b.DU.RDriver_iface.PRELRO_LO / D17b.DU.RDriver_iface.PRELRO_HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require U_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdInitHookU ZdInitModelU ZdInitRawU ZdInitRepU ZdFrameU ZdEndWalkU ZdRepU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitLibU () := KReplay.lz_vm "##GEI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8rw_cellsC:!slU4D17b2DU5DUImg5psegsC;!sn]2Zd;ZdInitRawU47zs_failC!v?15Logic3iffK!vX;4list02I!v8Z5Cells4cell00K!skf5!tx<3nat!y>/!sE71!uw,5Lists7ListDef6firstn!sE<repeatC!{Q@7Z_to_bv!{T>Z01!u{g1!t1@!|:H1!x`B1I!yA8and00C56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!uv`5csize!wm,7Classes9MorphismsDiff_impl_subrelation!|Yai>ZiCopyWalkULem>!~H'_cons2!t\?NReflexive_partial_app_m!sF&!sa?:respectfu!}m-7Program6Basics4impl!sk?B!u{-_proper!sU5>!sU+_Prop@and_iff!tt+!yA=uni!|c0!tO5F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!sY?I!sY,!sc0!s\7?R!yX'!s6%=iff_!xB+!ymb:ZiEnd!yl$9zs4!yj%I4!|N&9micromega:ZM!s1';!|c%!t:$!#:l-!}z80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKindI!yyA!t\=4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op201!v8<8B!u&&C!y%@CZ!sT$Checker_soundK!#7c62eq!#7}3!w/-bool!#C1-!sF8!#8e82eq!xP8!tt-=!tt0C!z9<4find!#@578eq_ind_r!uS83and!#48@5flip!#7S?Iiff_flip!#964!s\,!#7#1flip!t}86!t}%".
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the log after the state's event *)
Definition di_rest (bit : Z -> bool) (n ws hs lbs : Z) : list zev :=
  [ZdInitHookU.zev_of (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n) ws 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n) hs 2;
   ZdInitHookU.zev_of (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n) lbs 4]
  ++ (if ZdInitModelU.anyd bit n
      then ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk4 n)) (ZdInitModelU.tk4 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk3 n)) (ZdInitModelU.tk3 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk2 n)) (ZdInitModelU.tk2 n))
           ++ ZdEndWalkU.oZF (ZdInitModelU.ob (bit (ZdInitModelU.tk1 n)) (ZdInitModelU.tk1 n)) ++ [ZF (Z.to_N n)]
      else []).

Lemma di_log_cons : forall bit n ws hs lbs,
  ZdInitModelU.di_log bit n ws hs lbs
  = ZdInitHookU.zev_of (bit n) n 1 5968 :: (if bit n then [] else di_rest bit n ws hs lbs).
Proof. intros bit n ws hs lbs. unfold ZdInitModelU.di_log, di_rest. destruct (bit n); reflexivity. Qed.

Lemma hook_X_img' : forall a, HookU.hook_X a -> AddrU.img_lo <= a < AddrU.img_hi.
Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section L.
  Context {rc : runConstT}.

  (** a range inside a heap block: outside the image, below ATOP *)
  Lemma pv_heap : forall st LB (m : mem) A n,
    RHEAP st LB m -> (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) -> 0 <= n ->
    (forall a, A <= a < A + n -> ~ HookU.hook_X a) /\ A + n <= ATOP /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A).
  Proof.
    intros st LB m A n HP (b & Hb & B1 & B2) N0.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
    split; [|split; lia].
    intros a Ha HX. apply hook_X_img' in HX. lia.
  Qed.

  (** r9 (ZdStmtDU r9,             's ZC placement ruling): a range in a heap block OR in the caller's frame
      [SP, ab) with ATOP <= SP: apart from hook_X, below ATOP or at SP and above, and outside the image *)
  Lemma pv_place : forall st LB (m : mem) A n SP ab,
    RHEAP st LB m -> ATOP <= SP -> SP <= ab -> 0 <= n ->
    ((exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b) \/ (SP <= A /\ A + n <= ab)) ->
    (forall a, A <= a < A + n -> ~ HookU.hook_X a) /\ (A + n <= ATOP \/ SP <= A)
    /\ (A + n <= AddrU.img_lo \/ AddrU.img_hi <= A) /\ A + n <= ab.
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
    RHEAP st LB m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch W m m' -> wmono psegs m m' -> Forall (lib_ok LB ab) W ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ RHEAP st LB m'.
  Proof.
    intros st LB m m' d errv ab W HP ALLOCINJ ERR AUX MU WM FW.
    pose proof (@ATOP_lo rc) as AL.
    (* every write lies outside the image *)
    assert (OUT : Forall (fun iv : Z * Z => snd iv <= ab /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv)) W).
    { eapply Forall_impl; [| exact FW]. intros [lo hi] [(H1 & H2)|(b & Hb & B1 & B2)]; cbn [fst snd] in *.
      - split; [lia| right; lia].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (R1 & R2 & R3 & R4 & R5).
        pose proof AUX as (av & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    assert (D : forall a k, AddrU.img_lo <= a -> a + k <= AddrU.img_hi -> disjoint_from W a k).
    { intros a k Ha Hk. eapply MallocTree.Forall_disjoint_from; [exact OUT|]. intros lo hi (_ & H). cbn [fst snd] in H. lia. }
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    split; [|split; [|split]].
    - unfold allocinj_cells. unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply D; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply D; cbn; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply D; cbn; lia]|].
      exists rest. split; [exact RL|].
      (*             speed: EXT is one CB 4096: unfold the size only (cbn computed 4096 + 0 in unary nat, 2.8 s u) *)
      eapply rw_cells_transport;
        [exact EXT| exact MU| exact WM| apply D; [lia | cbn [cells_size csize]; rewrite ?Nat.add_0_r; lia]].
    - eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply D; unfold RERRNO; cbn; lia].
    - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact OUT]. intros [lo hi] (H1 & H2); cbn [fst snd] in *. split; [exact H1|].
      unfold RAUXV_CELL. lia.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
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
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply (ZiCopyWalkULem.rpres_of_munch' LB SP X W m1 m2); [exact MU| exact WM|]. clear MU WM.
    intros a Ha HC NX. induction FW as [|[lo' hi'] W HI FW IH]; cbn [outside]; [exact I|]. split; [|exact IH].
    destruct HI as [H|[(H1 & H2)|(b & Hb & B1 & B2)]]; cbn [fst snd] in *.
    - intros Ha'. exact (NX (H a Ha')).
    - intros Ha'. destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b' HP ltac:(apply in_or_app; right; exact Hb'))
        as (R1 & R2 & R3 & R4 & R5).
      lia.
    - intros Ha'.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP ltac:(apply in_or_app; left; exact Hb))
        as (R1 & R2 & R3 & R4 & R5).
      destruct HC as [HC|[[HC1 HC2]|(b' & Hb' & Hr)]]; [lia| pose proof (@ATOP_lo rc); lia|].
      assert (NE : blk_id b <> blk_id b').
      { intros E. apply (nodup_app_disj _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. apply in_map. exact Hb'. }
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)
                  ltac:(apply in_or_app; right; exact Hb') NE) as [D|D]; lia.
  Qed.
End F.

(** an 8-byte relro datum, untouched since the image (urelro_cells0) *)
Lemma ro_C8_pristine : forall (m : mem) a v, ArmStmtP.prelro_cells0 m -> image_bytes psegs a 8 = Some (le8 v) ->
  D17b.DU.RDriver_iface.PRELRO_LO <= a -> a + 8 <= D17b.DU.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. pose proof (U_zmisc.ro_CB_pristine m a 8 (le8 v) U I L H) as (_ & B).
  split; [cbn; tauto|]. cbn [cells_bytes cbytes] in B |- *. exact B.
Qed.

(** the same from the image's bytes as computed (their well-formedness proofs differ from le8's, their values not) *)
Lemma bytes_eq_unsigned : forall (l1 l2 : list byte), map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; cbn in E; try discriminate E; [reflexivity|].
  injection E as E1 E2. f_equal; [apply bv_eq; exact E1| exact (IH _ E2)].
Qed.

Lemma ro_C8_pristine' : forall (m : mem) a v, ArmStmtP.prelro_cells0 m ->
  option_map (map bv_unsigned) (image_bytes psegs a 8) = Some (map bv_unsigned (le8 v)) ->
  D17b.DU.RDriver_iface.PRELRO_LO <= a -> a + 8 <= D17b.DU.RDriver_iface.PRELRO_HI -> ro_cells psegs m a [C8 v].
Proof.
  intros m a v U I L H. destruct (image_bytes psegs a 8) as [bs|] eqn:E; cbn in I; [|discriminate I].
  injection I as I. apply ro_C8_pristine; [exact U| rewrite E; f_equal; apply bytes_eq_unsigned; exact I| exact L| exact H].
Qed.

(** strm->msg after `strm->msg = Z_NULL` *)
Lemma zs_msg0_msg : forall (m : mem) pv, rw_cells psegs m pv ZdInitRawU.zs_msg0 -> 0 <= pv ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 0)].
Proof.
  intros m pv H P0. apply ZdInitRepU.cell_rw8.
  - eapply ZdInitRepU.st_C8; [exact H | reflexivity | lia | reflexivity].
  - pose proof H as (_ & W). change (Z.of_nat (cells_size ZdInitRawU.zs_msg0)) with 112 in W.
    eapply ZdFrameU.wr_at_sub; [exact W | lia | lia | lia].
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
  Lemma obody_rp : forall st LB (m m' : mem) SP o k req, RHEAP st LB m -> rpres LB SP HookU.hook_X m m' -> obody m o k ->
    (forall q A b, o = Some (q, A, b) -> In (q, A, req) LB /\ HOOK_HDR + Z.of_nat k <= req) -> obody m' o k.
  Proof.
    intros st LB m m' SP [[[q A] b]|] k req HP RP H HB; cbn [obody] in *; [|exact I].
    destruct H as [H L]. split; [|exact L]. destruct (HB q A b eq_refl) as (IN & SZ).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP IN) as (R1 & R2 & R3 & R4 & R5).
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
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. left. reflexivity. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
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
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi (b & Hb & H1 & H2). cbn [fst snd] in H1, H2.
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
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
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req) HP ltac:(apply in_or_app; left; exact IN))
      as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd] in R1, R2, R3, R4, R5.
    eapply MallocTree.Forall_disjoint_from; [exact FW|].
    intros lo hi [(b & Hb & H1 & H2)|HA]; cbn [fst snd] in *; [|unfold HOOK_HDR in *; lia].
    assert (NE : blk_id (q, A, req) <> blk_id b).
    { intros Eq. apply (nodup_app_disj _ _ (blk_id (q, A, req)) ND (in_map _ _ _ IN)). rewrite Eq. apply in_map. exact Hb. }
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; left; exact IN)
                ltac:(apply in_or_app; right; exact Hb) NE) as [D|D];
      cbn [blk_addr blk_size fst snd] in D; unfold HOOK_HDR in *; lia.
  Qed.

  (** ranges inside distinct heap blocks are pairwise apart (ZdRepU.all_apart) *)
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
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IB (IN b' (or_introl eq_refl)) NE) as [D|D]; lia.
    - apply IH; [intros b'' Hb''; apply IN; right; exact Hb''| intros H; apply NI; right; exact H].
  Qed.

  Lemma all_apart_blocks : forall st L (m : mem) (xs : list (Z * Z)) (bs : list block),
    RHEAP st L m -> (forall b, In b bs -> In b L) -> List.NoDup (map blk_id bs) ->
    Forall2 (fun (x : Z * Z) (b0 : block) => blk_addr b0 <= fst x /\ fst x + snd x <= blk_addr b0 + blk_size b0) xs bs ->
    ZdRepU.all_apart xs.
  Proof.
    intros st L m xs bs HP IN ND F2. revert IN ND.
    induction F2 as [|[a k] b xs bs Hx F2 IH]; intros IN ND; cbn [ZdRepU.all_apart]; [exact I|].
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
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HI q A b eq_refl)) as (R1 & R2 & R3 & R4 & R5).
    cbn [blk_addr blk_size fst snd isnone oval] in *. split; [reflexivity| lia].
  Qed.
End O.

(** one 8- / 4-byte cell of a cell list, as its own cell list *)
Lemma sub_C8 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 8 <= sz ->
  rw_cells psegs m (A + o) [C8 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepU.cell_rw8.
  - eapply ZdInitRepU.st_C8; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameU.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma sub_C4 : forall (m : mem) A sz cs o x, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = sz ->
  cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) -> 0 <= A -> 0 <= o -> o + 4 <= sz ->
  rw_cells psegs m (A + o) [C4 (Z_to_bv 64 x)].
Proof.
  intros m A sz cs o x H SZ C A0 O0 OS. apply ZdInitRepU.cell_rw4.
  - eapply ZdInitRepU.st_C4; [exact H| exact C| exact O0| reflexivity].
  - pose proof H as (_ & W). rewrite SZ in W. eapply ZdFrameU.wr_at_sub; [exact W| lia| lia| lia].
Qed.

Lemma di_s5_size : forall b pv st wr wb9 ml W P H B,
  Z.of_nat (cells_size (ZdInitRawU.di_s5 b pv st wr wb9 ml W P H B)) = 5968.
Proof. intros. vm_compute. reflexivity. Qed.

(** the z_stream after the failure tail's msg store: strm->msg, and the four cells deflateEnd reads *)
Lemma zs_fail_parts : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawU.zs_fail S) ->
  rw_cells psegs m (pv + 48) [C8 (Z_to_bv 64 AddrU.d_lit_zerr_insufficient_memory)]
  /\ rw_cells psegs m (pv + 56) (ZiEndWalkU.zs4_cells S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitLibU ()) [] "#$N+p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;Q10Q11Q!sG%9O1S1:O1pB1000g002]S1;Q1;g003;S1<g004AS1=f2f1g005If0O1O4g006\S1>Q1<Q1=f3f2g0075S1?g007US1@g008ZS1Ag009_S1BQ!s%~!s%Tg00:>O1!s$1S1C!s93!sI5D!sIC!s$3S1Eg00:]Q1:Q!s1$;<S1FQ1:g00;[S1GQ19g00<AS1HO2S1I!uEUE!tTD3O3O2S1JQ1?Q!wa$<_S1KQ1GQ18g00=dS1LQ!yl4!yo%>BS1M!s7'M!s%$6!t9>2O1S1N!t7%Q!t2'f!s>$!s;2Q!tB,M!s%72!s+-!s/+!{I&O!t>'S1P!tW9S1Q!tZ%R!tEL!s;+!sy<S!sy%T!sy4H!s?%U!s?'AQ1DQ!xU$Q1IQ1D!wF%Vg00>gS1WQ1@O1O3S1XO3S1YO3S1ZO3S1[O3S1\O3S1]O3!|t$?GS1^!|t,!t-'JQ!sk-_O4!sH'g00?bS1`!}F$@?S1ag00@_S1bQ1J!u:%cO2Q1]O4O2S1dO2g00AcS1e!sh&4f3!t2-!s/%!x<42!ud%fQ!u#%gO3S1hO3O4Q!tz+!sn$_O4S1i!s8'Q1`f3Q1cO2S1jQ1hO4S1kO2f0O3i205lemmapB0120g00BTS1l!uh%J!tP$\O5f0O2Q1dQ1>Q1k!t9-Q1j!ty-!v6,m!v6+4Q1`!sL$aQ1bQ1N!v$%nO2Q1g!v$%o!v$$D1S1pp-0!s%%i211BpB1121Q1>g00DlS1q!sB%!s7%ESS1rO4S1sQ1^g00F1S1t!sf+!sa%!#6Y$S1uQ!sb'!sA%000!u@$!sw,Q1>O4S1vO4S1w!sw&`S1x!s_2!t]%Q1s!y7$GRS1yg00H2S1z!sM7>g00He!t0%O2S1{Q1vQ1sQ!sT'!sK%Q1{!s+$rQ1eO8O8O7S1|!v\&5f4!x:&}g00IRS1~!ux+JE!s1+K;O3S20Q1}!w>+5Q1`f4!xb%21!yf<3!yf$22!yf%23!ya15Q21Q1mO4S2!s~/!s<$nO2S25Q23O4S26!yc$;!yZ%Q1l!y0&NQ!zh%!yV&^Q1iQ1oO2Q1>Q26!t605!th&22!y^,!uC0!sI$!y[$22!~s$!u&$4O2S27O2Q!yS-!wo/!t2$!vl'6f5!vl%28Q!vg'Q20Q28!uk/6Q1`f5!vX&9!uu&:!sC-Q29!uu&;!vm34!vm%<!vm$O4S2=!un%2:!t-/!s^+2<!uc/S2>!t40;!uf'<!uf%S2?!ui$S2@O2S2A!ul<v!t;$x!tD$!u]/:O4Q2=Q2Af0O;!wt/!wF$22Q1RQ1Z!wt-}!u2$4Q27O2!w|&@!u?0?!uw'R!~\-2B!x#+!u?%?!~\'R!~\$2CO2Q1Z!x&%D!x&J7f6!x&&E!uK1E!x&/7Q1`f6!x&&F!x&&G!sF1Q2F!x,&H!x,35!x,%I!w\1J!sc0H!w\'I!w\'K!w\&LO2S2M!x_&!tC$2J!tI/2KQ2BO4S2N!sw0KQ2CO2S2O!v2$S2PO2S2QO2S2R!xPEG!v'1GO4Q2MQ2R!s^CJ!s^1JO4Q2LQ2Q!y0%!y2/!xT%RQ1TQ1Y!y2,28!{>,2>Q2DO2!y:+P!ul0O!w+'T!y:/S!y:+!u|%O!y:'T!y:%TO2Q1Y!y:%U!y:J8f7!y:&V!uU1V!y:/8Q1`f7!y:&W!y:&X!sF1Q2W!y:&Y!y:36!y:%Z!y:1[!sf3Y!y='Z!y='\!xl&]!sN0\!xl&^!xl&_O2S2`O2S2a!w/&!ti$!t/%2]!t5/2^Q2SO4S2b!sx0^Q2TO2S2c!v^$S2dO2S2eO2S2fO2S2g!ykEX!v\1XO4Q2aQ2g!s^C[!s^1[O4Q2`Q2f!s^C]!s^1]O4Q2_Q2e!zK'!zM/!yg%TQ1UQ1X!zM-EQ!}+22NQ2U!zS%!zU&d!v[0c!xG'U!zU/h!zU+!vk%c!zU'U!zU%iO2Q1X!zU%j!zUJ9f8!zU&k!u_1k!zU/9Q1`f8!zU&l!zU&m!sF1Q2l!zU&n!zU37!zU%o!uC/pO4S2q!si3n!zX'o!zX'r!zX&s!sQ3r!z[&t!z#&u!sD0t!z#&v!z#&wO2S2xO2S2yO2S2z!w`&!u:$!tU%!t0%2u!t6/2vQ!w<-!t$%vQ!w/0{O2S2|O2S2}O2S2~!{$Em!w/1mO4Q2zQ2~!s^Cq!s^1qO4Q2yQ2}!s^Cs!s^1sO4Q2xQ2|!s^Cu!s^1uO4Q2wQ2{!{`,!{b/!zt%UQ1V!xT+!{g,VQ!#3372bQ2j!{m'!sQ&kQ!z44!#Q:-!#OH+30O2S3!#D1$!sZ1Q31!s[$5O1S32O2S33Q2p!sL53Q!sD%4!yy$!sD34!sD&5!yv$!sD35!sD&6!y7436!sA$!y7&!uR/!sK%:Q1`f9Q3!v:$!#KR+!s=&!uc0M!#R:+!um,7O2g00KkS38f8Q1QQ1SQ1HO4O4O2f0!st&;f:!~5$!tE,<Q1`f;!tE$S39!vT2<!u/$9!uJ&:!}v3:!#TU$!#Fy-!s`1:!s`&;!vh2!sD%;!sD&<!vh2!sD%<!sD&=!vh/!sA%=!vhA=Q1`f<!uI&>!uI2=!sh$>!t'&?!uI3;!uI=!s`%?!s`&@!uI2!sD%@!sD&A!uI2!sD%A!sD&B!uI/!sA%B!uI5!sd,>Q1`f=!y14!s='7O2Q38f<!xc;?Q1`f>!se/!t#'@Q1`Q1`f?!sC%!tl%C!v23>!v2=!sg$3C!s`&D!v22!sD%D!sD&E!v22!sD%E!sD&F!v2/!sA%F!v2?A!u1&@!u1/G!u13?!u1=!sg$3G!s`&H!u12!sD%H!sD&I!u12!sD%I!sD&J!u1/!sA%J!u13!sb,BQ1`fA!x;4!s='!x;&@!x;;C!un&B!un,!uk3A!uk=D!sd%Q1`fC!sg-!u>%K!uz2!sS$3K!sD&L!uz2!sD%L!sD&M!uz/!sA%M!uz=E!tU,D!tU4N!tU2!sS$3N!sD&O!tU2!sD%O!sD&P!tU/!sA%P!tU1!s`,FQ1`fE!wO4!s='!wO&D!wO;G!u:,F!u:2!u72H!sP+Q1`fG!sS3!u0%Q!uN2!s[$3Q!sD&R!uN/!sA%R!uN;I!t=0H!t=9S!t=2!s[$3S!sD&T!t=/!sA%T!t=/!s^,JQ1`fI!vc4!s='!vc&H!vc;K!tz0J!tz7!tw2L!sX/Q1`fK!s[8!u>%U!u>/!s`$3U!u>9M!s}3L!s}>V!s}/!s`$3V!s},!s{,NQ1`fM!v;4!s='!v;&L!v;;O!tb3N!tb<!t_/P!s]2Q1`fO!s`=!u--;Q1Wg00M?S3WO1g00MkS3XQ!s3&NKQ1;f1O2S3Yg00NiS3ZQ1;!sB$OGS3[g00OkS3\!s;'PVS3]g00Q5S3^Q3^g00QUS3_g00R5S3`!#s>$R`S3a!s1%SC!tR$3O2S3bg00SfS3c!s9$LQ17O1S3dO2O3S3eg00TIS3fQ!sa$!s+1bQ!s[%30O2O3!s3'!x#$gO3S3hQ!s-%iO4Q1yO7g00U0Q!u,&Q3_O2S3jg00URf0f2g00VDg00V^S3kg00W>S3lO2g00W^S3mQ!s;$X8f0f!vk$lO3dg00Xd!u,$Hf!#Sq$3ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125!u7$m!sx$`f0Q3dO2S3o!xL,0!xL,S3p!s-&qO3pB1125f0fQO1i267__arith!t1$6!sx,P!sx$!su,P!yC2O3g00YCS3r!sW%!sM&Q!yj31;!z@&Sf0Q2BO4i271z!u9$7!#FF$Q!u2&sf0O6!sS&RQ3s!#6/%;Q1W!z+$Q!z4&Q3YQ!y{&Q3[!wj,]Q!yg$Q3_Q!y]$!xi3!#GT24!#GO-t!yZ%uQ!yU,i!y%&v!y%&Q3jQ3n!wr%!wf%!w]%!wU9tO2S3w!~e$q!wC&x!wC-SO1!w83R!s[$!}X0R!}X7O3Q!w;1Q1`fS!~&8!wC+Uf0Q2SO!tz%7!#\$$S!ts&y!w>-TQ3y!#6Z%!w>y!#w7'!#Ko/O1S3z!wH%{!wH-v!wH$!wEXzO2S3|!wE$x!vT&!wB+U!wB5T!sX$Q!#5w1T!#5w;!wJ7Q1`fU!#6Q<!wR+Wf0Q2h!wR+6!s^&!u$$}!wR-VQ3}!#7i%!wRl37!w+%~!w+$h!vyX7O2S40Q3p!vq-W!vq5V!#:j$!v6%V!v6,!vY1fW!vP-!vA+Yf0!#F>2WO2O1S4!#FA,S42!vc+D!sq&!tj$3!vc-XQ43!sq3V!#G12g00YaS4!#;r&YQ1`fX!#=83!s='!t2$5Q38fW!#=;/S46fIQ1!#oa&YQ4!#ri&41!#mt,!#gi&2hO3S47O3S48!#H^0!s`$42O4S49!tJ-!sv$aQ1bQ4!|C%2S4:Q48O4S4;O2O2g00Z<S4<!#Y~$!#ZJ$Q1rf0f1O2i281y!vL$8i291x!s1$9S4=g00Z^S4!u,'ZQ1`fY!u\&!#Rh3X!wL%@Q!u&3ZQ!sS+4@!#gx/4A!t$-!sL$!u:%@!u:'B!u:&CO2f0O7!#[l+!u~%1Q1RQ47O5Q1>Q4;!vE0:!#`~$4D!vE0:!#`{$4EQ47O4S4F!#G1$!#]W7!#|y/[T!sI+Q1rO4S4GO4S4H!tB$tQ1uQ1w!s2$!#|=94H!|_$Q!#|39Q!#{~$4H!#{~84GQ!x&'Q4=Q4>O4!#|4%4IQ4A!#_G/4AO4S4JQ4C!wI0B!v-&K!w90B!v-&L!v-&MO2S4N!#{,0!vk$!#p'$2h!w2&F!w20!#TX&!w/-EQ2T!#E=%O2S4O!w+;!v`%!u<%4JQ4N!s5$K!u10L!t,/!u-%L!t,1PO!#d\B4K!vC1KO4Q4MQ4P!#xu2!uE$!#kB%!#b^&!#6d_e!#:T,~!#:TV!#C@$40!#:J2Y!#6W4X!#Bx'4!#b7$O3g00\2S4Q!sH&Y!#B0$4R!s6$!w''[Q1`fZ!#7<%!~51Y!#Us<[!#C=%!sn20!}}$CO1S4SO2S4T!x,/[!tk$TQ4S!x,+O2O2!#7R$!w-`!#B~-e!w-X!#Bq$o!w-3Z!w-5Y!#Bn'4R!#:X&!w%+Z!#As$4U!w%0\Q1`f[!w%8Z!w%3S4V!s_5d!#U~%S4W!sC-!#CC%!sR+4T!vtq!#BR-u!vtX!#BH$w!vt3[!vt5Z!#BH'4U!vt4[!#A=$4X!vt0]Q1`f\!vt8[!zw=!s\'d!#Yq3!s@'t!#VF'!s=%!#Bv%!vu044Q!wn%!wW0!tz&!xp$Y!sj$S4Z!we,X!sn$S4[O2S4\O2f3!sn$WQ4\f9!s1$ZQ4[f7f5O4O4O4!v+$Y!v+$f0O6i2:1H!vV$:!#A[%Z!u=%!sG'!sB,4?!s;4^Q49!s+$DQ4OO2O2e!#_O%46eO4i2;3H5!sS%;!sY%i2<3H80!s3$<!s9'=3H7!xa%=!s9'>3H64!s3$>!s9'?3_H0!vH$?!s+$<f1f0O2n211100001012!s/$0!sL%:!s+$=!sLH>!sLH;!sL'0!sL:i2@3H48!s3$@!syCi2A2_H!s2$A!sR?2!tM$!s+A!sv%B1S!s1$Bi2C2pv!s2$Ci2D1m!s1$Do").
Qed.

(** the replay's table after the outcome at tick i *)
Definition dgo (d : DS) (i : Z) (o : option (bptr * Z * list byte)) (req : Z) : DS :=
  match o with None => d | Some (q, _, _) => ZdInitHookU.d_grant d i q req end.
